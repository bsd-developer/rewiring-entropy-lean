import PhysicsLab.Repair.TheoremF

/-! A deficit in the expected total volume of fixed-radius
    balls forces the entropy bound of Theorem F. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical ENNReal
noncomputable section

variable {V C : Type*} [Fintype V] {D r : ℕ} {X : Network V C D}

/-- All sites within r hops of the root in the current connected network. -/
def hopBall (X : Network V C D) (r : ℕ) (z : V) : Finset V :=
  univ.filter fun x => X.val.1.dist z x ≤ r

/-- Closed-ball volume of the D-regular tree, counting the root. -/
def treeVolume (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (D-1) * treeVolume D i + 2

private lemma center_mem (X : Network V C D) (r : ℕ) (z : V) : z ∈ hopBall X r z :=
  mem_filter.mpr ⟨mem_univ _,by simp⟩

private lemma volume_cap (X : Network V C D) (r : ℕ) (z : V) :
    (hopBall X r z).card ≤ (D+1)^r := by
  induction r with
  | zero =>
    have sub : hopBall X 0 z ⊆ {z} := by
      intro x hx
      exact mem_singleton.mpr (X.property.1.dist_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero (mem_filter.mp hx).2)).symm
    simpa using card_le_card sub
  | succ r ih =>
    let star := fun y => insert y (X.val.1.neighborFinset y)
    have bound (y) (_ : y ∈ hopBall X r z) : (star y).card ≤ D+1 := by
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      rw [card_neighborFinset_eq_degree]
      exact X.property.2 y
    have sub : hopBall X (r+1) z ⊆ (hopBall X r z).biUnion star := by
      intro x hx
      have hd := (mem_filter.mp hx).2
      obtain ⟨p,hp⟩ := X.property.1.exists_walk_length_eq_dist x z
      rw [dist_comm,← hp] at hd
      apply mem_biUnion.mpr
      cases p with
      | nil => exact ⟨z,center_mem X r z,mem_insert_self z (X.val.1.neighborFinset z)⟩
      | @cons _ y _ adj tail =>
        rw [Walk.length_cons] at hd
        refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,
          mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr adj.symm)⟩
        rw [dist_comm]
        exact (dist_le tail).trans (by omega)
    rw [pow_succ]
    exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ bound).trans
      (Nat.mul_le_mul_right _ ih))

private lemma clean_tree (X : Network V C D) (r : ℕ) (z : V) {h : ℕ} (cap : (D+1)^r ≤ h)
    (clean : ∀ y ∈ hopBall X r z, y ∉ countedSites X h) :
    (X.val.1.induce (hopBall X r z : Set V)).IsTree := by
  let S := (hopBall X r z : Set V)
  let H := X.val.1.induce S
  let root : S := ⟨z,center_mem X r z⟩
  have toSite (x : S) : H.Reachable root x := by
    obtain ⟨p,len⟩ := X.property.1.exists_walk_length_eq_dist z x.val
    have near : ∀ y ∈ p.support, y ∈ S := by
      intro y hy
      have d := (dist_le (p.takeUntil y hy)).trans (p.length_takeUntil_le_length hy)
      exact mem_filter.mpr ⟨mem_univ _,d.trans (len.le.trans (mem_filter.mp x.property).2)⟩
    exact ⟨p.induce _ near⟩
  have : Nonempty S := ⟨root⟩
  refine ⟨⟨fun x y => (toSite x).symm.trans (toSite y)⟩,?_⟩
  intro x p cyc
  have short : p.length ≤ (hopBall X r z).card := by
    simpa using cyc.support_nodup.length_le_card
  let f := (SimpleGraph.Embedding.induce (G := X.val.1) S).toHom
  apply clean x.val x.property
  refine mem_filter.mpr ⟨mem_univ _,Or.inr (mem_filter.mpr ⟨mem_univ _,x.val,
    p.map f,Walk.IsCycle.map (f := f) Subtype.val_injective cyc,?_,(p.map f).start_mem_support⟩)⟩
  exact (Walk.length_map f p).le.trans (short.trans ((volume_cap X r z).trans cap))

-- In the larger ball all old vertices retain D incident edges.
-- Each new vertex contributes at least one to the same degree sum.
private lemma grow (X : Network V C D) (hd : 3 ≤ D) (i : ℕ) (z : V)
    {h : ℕ} (cap : (D+1)^(i+1) ≤ h)
    (clean : ∀ y ∈ hopBall X (i+1) z, y ∉ countedSites X h) :
    (D-1) * (hopBall X i z).card + 2 ≤ (hopBall X (i+1) z).card := by
  let S := hopBall X i z
  let T := hopBall X (i+1) z
  let H := X.val.1.induce (T : Set V)
  let root : (T : Set V) := ⟨z,center_mem _ _ _⟩
  have tree : H.IsTree := clean_tree X (i+1) z cap clean
  have inner (x : (T : Set V)) (hx : x.val ∈ S) : H.degree x = D := by
    have sub : X.val.1.neighborSet x.val ⊆ (T : Set V) := by
      intro y hy
      have tri := X.property.1.dist_triangle (u := z) (v := x.val) (w := y)
      rw [dist_eq_one_iff_adj.mpr hy] at tri
      exact mem_filter.mpr ⟨mem_univ _,tri.trans (Nat.add_le_add_right (mem_filter.mp hx).2 _)⟩
    have d : X.val.1.degree x.val = D :=
      le_antisymm (X.property.2 _) (le_of_not_gt fun miss =>
        clean _ x.property (mem_filter.mpr ⟨mem_univ _,Or.inl miss⟩))
    convert (degree_induce_of_neighborSet_subset (G := X.val.1) (v := x) sub).trans d using 1
    congr 1
    exact Subsingleton.elim _ _
  let f (x : V) := 1 + (if x ∈ S then D-1 else 0)
  have low : ∑ x ∈ T, f x ≤ ∑ x, H.degree x := by
    rw [sum_subtype T (p := fun x => x ∈ (T : Set V)) (fun _ => Iff.rfl)]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : x.val ∈ S
    · rw [inner x hx]
      simp only [f,hx,↓reduceIte]
      omega
    · simp only [f,hx,↓reduceIte,add_zero]
      have ne : x ≠ root := fun eq => hx (eq.symm ▸ center_mem X i z)
      exact (tree.connected x root).degree_pos_left ne
  have filter : T.filter (· ∈ S) = S := by
    ext x
    refine mem_filter.trans ⟨fun h => h.2,fun hx => ⟨?_,hx⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,Nat.le_succ_of_le (mem_filter.mp hx).2⟩
  have eq : H.edgeFinset.card + 1 = T.card :=
    tree.card_edgeFinset.trans (Fintype.card_coe T)
  unfold f at low
  rw [sum_add_distrib,← sum_filter,filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_comm S.card,sum_degrees_eq_twice_card_edges] at low
  change (D-1) * S.card + 2 ≤ T.card
  omega

private lemma local_volume (X : Network V C D) (hd : 3 ≤ D) (r : ℕ) (z : V)
    (clean : ∀ y ∈ hopBall X r z, y ∉ countedSites X ((D+1)^r)) :
    treeVolume D r ≤ (hopBall X r z).card := by
  suffices ∀ i ≤ r, treeVolume D i ≤ (hopBall X i z).card from this r le_rfl
  intro i hi
  induction i with
  | zero => exact card_pos.mpr ⟨z,center_mem _ _ _⟩
  | succ i ih =>
    rw [treeVolume]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (by omega))) (le_refl 2)).trans ?_
    refine grow X hd i z (Nat.pow_le_pow_right (by omega) hi) ?_
    intro y hy
    exact clean y (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.trans hi⟩)

/-- Total closed r-ball volume. Summing over roots retains their multiplicity. -/
def totalVolume (X : Network V C D) (r : ℕ) : ℕ :=
  ∑ z, (hopBall X r z).card

private lemma loss_budget (X : Network V C D) (hd : 3 ≤ D) (r : ℕ) :
    Fintype.card V * treeVolume D r ≤ totalVolume X r +
      (countedSites X ((D+1)^r)).card * ((D+1)^r * treeVolume D r) := by
  let h := (D+1)^r
  let M := countedSites X h
  let bad := M.biUnion (hopBall X r)
  have bound : bad.card ≤ M.card * h :=
    card_biUnion_le_card_mul M _ h (fun y _ => volume_cap X r y)
  have per (x : V) : treeVolume D r ≤ (hopBall X r x).card +
      (if x ∈ bad then treeVolume D r else 0) := by
    by_cases hx : x ∈ bad
    · simp [hx]
    simp only [hx,↓reduceIte,add_zero]
    refine local_volume X hd r x ?_
    intro y hy hit
    have close := (mem_filter.mp hy).2
    rw [dist_comm] at close
    exact hx (mem_biUnion.mpr ⟨y,hit,mem_filter.mpr ⟨mem_univ _,close⟩⟩)
  have all := sum_le_sum (s := univ) fun x _ => per x
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← sum_filter,
    show univ.filter (· ∈ bad) = bad by ext; simp,sum_const,smul_eq_mul] at all
  refine all.trans (Nat.add_le_add le_rfl ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ bound

/-- An expected volume deficit at one fixed radius suffices for extensive
    imbalance and entropy production on the full channels of Theorem F.
    There is no pointwise assumption on the roots or network samples. -/
theorem ball_flux (C : Type*) [Fintype C] (D R r : ℕ) (hd : 3 ≤ D) (hr : 1 ≤ r)
    {δ u U : ℝ} (hδ : 0 < δ) (hu : 0 < u) (huU : u ≤ U) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ 4 ≤ n₀ ∧
      ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V →
      ∀ (q : Move V C D → ℝ) (rates : ∀ e, u ≤ q e ∧ q e ≤ U),
      ExchangeLocal R q → ∀ π : Network V C D → ℝ,
      (∀ X, 0 ≤ π X) → (∑ X, π X) = 1 →
      ∑ X, π X * totalVolume X r ≤ (1-δ) * Fintype.card V * treeVolume D r →
      let Q := graphChannels q (fun e => hu.trans_le (rates e).1)
      c * Fintype.card V ≤ J Q π ∧
      ENNReal.ofReal (4 * c * Fintype.card V) ≤ production Q π := by
  let h := (D+1)^r
  have hh : 3 ≤ h := (show 3 ≤ D+1 by omega).trans (Nat.le_self_pow (by omega) _)
  have pos : (0:ℝ) < h := Nat.cast_pos.mpr (by omega)
  obtain ⟨c,n₀,hc,hn₀,main⟩ := theorem_f C D R h hd hh (div_pos hδ pos) hu huU
  refine ⟨c,n₀,hc,hn₀,?_⟩
  intro V _ hn q rates loc π nonneg prob small
  let n : ℝ := Fintype.card V
  let T : ℝ := treeVolume D r
  have ht : 0 < T := by
    apply Nat.cast_pos.mpr
    cases r <;> simp [treeVolume]
  have per (X : Network V C D) :
      π X * (n*T) ≤ π X * totalVolume X r +
      (π X * (countedSites X h).card) * (h*T) := by
    rw [mul_assoc (π X),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (nonneg X)
    dsimp only [n,T,h]
    exact_mod_cast loss_budget X hd r
  have all := sum_le_sum (s := univ) fun X _ => per X
  rw [← sum_mul,prob,one_mul,sum_add_distrib,← sum_mul] at all
  have counted : δ / h * n ≤ ∑ X, π X * (countedSites X h).card := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ pos).mpr
    apply (mul_le_mul_iff_left₀ ht).mp
    change _ ≤ (1-δ) * n * T at small
    linarith only [all,small]
  obtain ⟨imbalance,_,entropy,_⟩ := main V hn q rates loc π nonneg prob counted
  exact ⟨imbalance,entropy⟩

end
end PhysicsLab.Repair
