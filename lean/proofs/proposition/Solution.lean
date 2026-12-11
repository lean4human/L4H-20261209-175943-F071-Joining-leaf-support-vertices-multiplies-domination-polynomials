import Target

open Finset SimpleGraph
open scoped BigOperators

private def joinedRel {r : ℕ} {V : Fin r → Type*} (H : ∀ i, SimpleGraph (V i))
    (v : ∀ i, V i) (F : SimpleGraph (Fin r)) (x y : Σ i, V i) : Prop :=
  (∃ (i : Fin r) (a b : V i), x = ⟨i,a⟩ ∧ y = ⟨i,b⟩ ∧ (H i).Adj a b) ∨
    (F.Adj x.1 y.1 ∧ x = ⟨x.1,v x.1⟩ ∧ y = ⟨y.1,v y.1⟩)

private lemma join_iff {r : ℕ} {V : Fin r → Type*} (H : ∀ i, SimpleGraph (V i))
    (v : ∀ i, V i) (F : SimpleGraph (Fin r)) (x y : Σ i, V i) :
    (supportJoin H v F).Adj x y ↔ joinedRel H v F x y := by
  change x ≠ y ∧ (joinedRel H v F x y ∨ joinedRel H v F y x) ↔ _
  have hs : joinedRel H v F y x → joinedRel H v F x y := by
    intro h
    rcases h with ⟨i,a,b,hya,hxb,hab⟩ | ⟨hadj,hy,hx⟩
    · exact Or.inl ⟨i,b,a,hxb,hya,hab.symm⟩
    · exact Or.inr ⟨hadj.symm,hx,hy⟩
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact hs h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro he
    subst y
    rcases h with ⟨i,a,b,hxa,hxb,hab⟩ | ⟨hadj,_,_⟩
    · have h' : (⟨i,a⟩ : Sigma V) = ⟨i,b⟩ := hxa.symm.trans hxb
      exact hab.ne (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
    · exact hadj.ne rfl

private lemma adj_inside {r : ℕ} {V : Fin r → Type*} (H : ∀ i, SimpleGraph (V i))
    (v : ∀ i, V i) (F : SimpleGraph (Fin r)) (i : Fin r) {a b : V i}
    (h : (H i).Adj a b) :
    (supportJoin H v F).Adj ⟨i,a⟩ ⟨i,b⟩ :=
  (join_iff H v F _ _).2 (Or.inl ⟨i,a,b,rfl,rfl,h⟩)

private lemma adj_between {r : ℕ} {V : Fin r → Type*} (H : ∀ i, SimpleGraph (V i))
    (v : ∀ i, V i) (F : SimpleGraph (Fin r)) {i j : Fin r}
    (h : F.Adj i j) : (supportJoin H v F).Adj ⟨i,v i⟩ ⟨j,v j⟩ :=
  (join_iff H v F _ _).2 (Or.inr ⟨h,rfl,rfl⟩)

private noncomputable def restrictPart {r : ℕ} {V : Fin r → Type*}
    [∀ i, Fintype (V i)] (S : Finset (Σ i, V i)) (i : Fin r) : Finset (V i) := by
  classical
  exact univ.filter fun a => (⟨i,a⟩ : Sigma V) ∈ S

private lemma mem_restrictPart {r : ℕ} {V : Fin r → Type*}
    [∀ i, Fintype (V i)] (S : Finset (Σ i, V i)) (i : Fin r) (a : V i) :
    a ∈ restrictPart S i ↔ (⟨i,a⟩ : Sigma V) ∈ S := by simp [restrictPart]

private lemma sigma_restrictPart {r : ℕ} {V : Fin r → Type*}
    [∀ i, Fintype (V i)] (S : Finset (Σ i, V i)) :
    univ.sigma (restrictPart S) = S := by
  classical
  ext ⟨i,a⟩
  simp [Finset.mem_sigma, mem_restrictPart]

private lemma restrict_sigma {r : ℕ} {V : Fin r → Type*}
    [∀ i, Fintype (V i)] (T : ∀ i, Finset (V i)) (i : Fin r) :
    restrictPart (univ.sigma T) i = T i := by
  classical
  ext a
  simp [Finset.mem_sigma, mem_restrictPart]

private lemma local_domination {r : ℕ} {V : Fin r → Type*}
    [∀ i, Fintype (V i)] (H : ∀ i, SimpleGraph (V i))
    (v : ∀ i, V i) (F : SimpleGraph (Fin r)) {S : Finset (Σ i,V i)}
    (hS : IsDominatingSet (supportJoin H v F) S)
    (i : Fin r) (a : V i) (ha : a ≠ v i) :
    a ∈ restrictPart S i ∨ ∃ b ∈ restrictPart S i, (H i).Adj b a := by
  rcases hS ⟨i,a⟩ with hmem | ⟨x,hx,hxa⟩
  · exact Or.inl ((mem_restrictPart S i a).2 hmem)
  · rcases (join_iff H v F _ _).1 hxa with ⟨j,b,c,hxb,hac,hbc⟩ | ⟨_,_,hac⟩
    · have hj : j = i := (congrArg Sigma.fst hac).symm
      subst j
      have h' : a = c := eq_of_heq (Sigma.mk.inj_iff.mp hac).2
      subst c
      exact Or.inr ⟨b, (mem_restrictPart S i b).2 (hxb ▸ hx), hbc⟩
    · exact (ha (eq_of_heq (Sigma.mk.inj_iff.mp hac).2)).elim

private lemma component_dominates {r : ℕ} {V : Fin r → Type*}
    [∀ i, Fintype (V i)] (H : ∀ i, SimpleGraph (V i)) (v w : ∀ i,V i)
    (F : SimpleGraph (Fin r)) (hw : ∀ i u, (H i).Adj (w i) u ↔ u = v i)
    {S : Finset (Σ i, V i)} (hS : IsDominatingSet (supportJoin H v F) S) :
    ∀ i, IsDominatingSet (H i) (restrictPart S i) := by
  intro i a
  by_cases ha : a = v i
  · subst a
    have hwv : (H i).Adj (w i) (v i) := (hw i (v i)).2 rfl
    rcases local_domination H v F hS i (w i) hwv.ne with hm | ⟨b,hb,hadj⟩
    · exact Or.inr ⟨w i,hm,hwv⟩
    · have he : b = v i := (hw i b).1 hadj.symm
      subst b
      exact Or.inl hb
  · exact local_domination H v F hS i a ha

private lemma sigma_dominates {r : ℕ} {V : Fin r → Type*}
    (H : ∀ i, SimpleGraph (V i)) (v : ∀ i, V i)
    (F : SimpleGraph (Fin r)) (T : ∀ i, Finset (V i))
    (hT : ∀ i, IsDominatingSet (H i) (T i)) :
    IsDominatingSet (supportJoin H v F) (univ.sigma T) := by
  intro ⟨i,a⟩
  rcases hT i a with ha | ⟨b,hb,hba⟩
  · exact Or.inl (mem_sigma.mpr ⟨mem_univ _,ha⟩)
  · exact Or.inr ⟨⟨i,b⟩,mem_sigma.mpr ⟨mem_univ _,hb⟩,adj_inside H v F i hba⟩

private lemma union_connected {r : ℕ} {V : Fin r → Type*}
    (H : ∀ i, SimpleGraph (V i)) (v : ∀ i, V i)
    (F : SimpleGraph (Fin r)) (hH : ∀ i, (H i).Connected) (hF : F.Connected) :
    (supportJoin H v F).Connected := by
  let incl (i : Fin r) : H i →g supportJoin H v F :=
    ⟨fun a => ⟨i,a⟩, fun h => adj_inside H v F i h⟩
  let mid : F →g supportJoin H v F := ⟨fun i => ⟨i,v i⟩, fun h => adj_between H v F h⟩
  let : Nonempty (Sigma V) := hF.nonempty.map (fun i => ⟨i,v i⟩)
  refine Connected.mk ?_
  intro ⟨i,a⟩ ⟨j,b⟩
  exact (((hH i) a (v i)).map (incl i)).trans
    (((hF i j).map mid).trans (((hH j) (v j) b).map (incl j)))

private lemma polynomial_product {r : ℕ} {V : Fin r → Type*}
    [∀ i, Fintype (V i)] (H : ∀ i, SimpleGraph (V i)) (v w : ∀ i,V i)
    (F : SimpleGraph (Fin r)) (hw : ∀ i u, (H i).Adj (w i) u ↔ u = v i) :
    domPoly (supportJoin H v F) = ∏ i, domPoly (H i) := by
  classical
  let J := (univ : Finset (Finset (Sigma V))).filter (IsDominatingSet (supportJoin H v F))
  let D (i : Fin r) := (univ : Finset (Finset (V i))).filter (IsDominatingSet (H i))
  let z : Polynomial ℤ := Polynomial.X
  change (∑ S ∈ J, z ^ S.card) = ∏ i, ∑ T ∈ D i, z ^ T.card
  rw [Finset.prod_univ_sum]
  symm
  refine Finset.sum_bij' (fun T _ => univ.sigma T) (fun S _ => restrictPart S) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_filter.mpr ⟨mem_univ _, sigma_dominates H v F T
      (fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hT i)).2)⟩
  · intro S hS
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _,component_dominates H v w F hw (mem_filter.mp hS).2 i⟩
  · intro T _
    funext i
    exact restrict_sigma T i
  · intro S _
    exact sigma_restrictPart S
  · intro T _
    rw [Finset.card_sigma, Finset.prod_pow_eq_pow_sum]

theorem wishpool_solution : wishpool_target_prop := by
  intro r V _ _ H v w F hw
  refine ⟨?_, polynomial_product H v w F hw, union_connected H v F⟩
  intro S
  constructor
  · intro hS
    exact ⟨restrictPart S, component_dominates H v w F hw hS, (sigma_restrictPart S).symm⟩
  · rintro ⟨T, hT, rfl⟩
    exact sigma_dominates H v F T hT
