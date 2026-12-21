import PhysicsLab.Repair.CycleCover
import PhysicsLab.Repair.PatchLoad

/-! A positive expected density of vertices with vacant
    slots or on short simple cycles supplies bounded qualifying patches. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V C : Type*} [Fintype V] {D h r N : ℕ} {X : Network V C D}

/-- Count each site once, with degree taken in the full network. -/
def countedSites (X : Network V C D) (h : ℕ) : Finset V :=
  univ.filter fun x => X.val.1.degree x < D ∨ x ∈ shortCycleSites X.val.1 h

-- The two elementary size estimates use the same finite balls as MarkerPairs.
private def ballAt (X : Network V C D) (r : ℕ) (b : V) : Finset V :=
  univ.filter fun x => X.val.1.dist b x ≤ r

private lemma ballAt_upper (X : Network V C D) (r : ℕ) (b : V) :
    (ballAt X r b).card ≤ (D+1)^r := by
  induction r generalizing b with
  | zero =>
    have sub : ballAt X 0 b ⊆ {b} := by
      intro x hx
      exact mem_singleton.mpr (X.property.1.dist_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero (mem_filter.mp hx).2)).symm
    simpa using card_le_card sub
  | succ r ih =>
    have sub : ballAt X (r+1) b ⊆ insert b ((X.val.1.neighborFinset b).biUnion (ballAt X r)) := by
      intro x hx
      have hd := (mem_filter.mp hx).2
      obtain ⟨p,hp⟩ := X.property.1.exists_walk_length_eq_dist b x
      rw [← hp] at hd
      cases p with
      | nil => simp
      | @cons _ y _ adj tail =>
        rw [Walk.length_cons] at hd
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,(mem_neighborFinset _ _ _).mpr adj,
          mem_filter.mpr ⟨mem_univ _,(dist_le tail).trans (by omega)⟩⟩)
    have bound := card_biUnion_le_card_mul (X.val.1.neighborFinset b)
      (ballAt X r) ((D+1)^r) (fun y _ => ih y)
    rw [card_neighborFinset_eq_degree] at bound
    rw [pow_succ',Nat.add_mul,one_mul]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add (bound.trans (Nat.mul_le_mul_right _ (X.property.2 _)))
        (Nat.pow_pos (by omega))))

private lemma ballAt_lower (X : Network V C D) (hr : r ≤ Fintype.card V) (b : V) :
    r ≤ (ballAt X r b).card := by
  by_cases h : ∀ x, X.val.1.dist b x ≤ r
  · simpa only [ballAt, filter_true_of_mem (fun x _ => h x), card_univ] using hr
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨p,hp,hd⟩ := X.property.1.exists_path_of_dist b x
  refine (card_range r).symm.le.trans ?_
  apply card_le_card_of_injOn p.getVert
  · intro i hi
    have lt := mem_range.mp hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,(dist_le (p.take i)).trans ?_⟩
    rw [p.take_length]
    exact le_trans inf_le_left lt.le
  · intro i hi j hj eq
    exact hp.getVert_injOn (show i ≤ p.length from (mem_range.mp hi).le.trans (by omega))
      (show j ≤ p.length from (mem_range.mp hj).le.trans (by omega)) eq

private lemma ball_inside (X : Network V C D) (r : ℕ) (z : V) :
    Inside (ballAt X r z) X.val.1 := by
  let S := ballAt X r z
  have hz : z ∈ S := mem_filter.mpr ⟨mem_univ _,by simp⟩
  let H := X.val.1.induce (S : Set V)
  let center : (S : Set V) := ⟨z,hz⟩
  have toSite (x : (S : Set V)) : H.Reachable center x := by
    obtain ⟨p,len⟩ := X.property.1.exists_walk_length_eq_dist z x.val
    have near : ∀ y ∈ p.support, y ∈ (S : Set V) := by
      intro y hy
      have bound := (dist_le (p.takeUntil y hy)).trans (p.length_takeUntil_le_length hy)
      exact mem_filter.mpr ⟨mem_univ _,bound.trans (len.le.trans (mem_filter.mp x.property).2)⟩
    exact ⟨p.induce _ near⟩
  have : Nonempty (S : Set V) := ⟨center⟩
  exact ⟨fun x y => (toSite x).symm.trans (toSite y)⟩

private lemma internal_cycle {z x : V} (near : X.val.1.dist z x ≤ r)
    (hit : x ∈ shortCycleSites X.val.1 h) :
    ∃ v ∈ shortCycleSites (X.val.1.induce (ballAt X (r+h) z : Set V)) h, v.val = x := by
  obtain ⟨y,q,cyc,len,hx⟩ := (mem_filter.mp hit).2
  let S := (ballAt X (r+h) z : Set V)
  let p := q.rotate x hx
  have cycle : p.IsCycle := Walk.IsCycle.rotate hx cyc
  have bound : p.length ≤ h := (q.length_rotate x hx).le.trans len
  have all : ∀ v ∈ p.support, v ∈ S := by
    intro v hv
    have d := (dist_le (p.takeUntil v hv)).trans ((p.length_takeUntil_le_length hv).trans bound)
    exact mem_filter.mpr ⟨mem_univ _,X.property.1.dist_triangle.trans (Nat.add_le_add near d)⟩
  let w := p.induce S all
  have eq : w.map (SimpleGraph.Embedding.induce S).toHom = p := p.map_induce all
  have hw : w.IsCycle :=
    Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce S).toHom) (eq.symm ▸ cycle)
  have small : w.length ≤ h := by
    exact ((Walk.length_map (SimpleGraph.Embedding.induce S).toHom w).symm.trans
      (congrArg Walk.length eq)).le.trans bound
  refine ⟨⟨x,all _ p.start_mem_support⟩,mem_filter.mpr ⟨mem_univ _,_,w,hw,small,?_⟩,rfl⟩
  exact w.start_mem_support

private lemma local_count (X : Network V C D) (h r : ℕ) (z : V) :
    ((countedSites X h) ∩ ballAt X r z).card ≤
      patchVacancies (ballAt X (r+h) z) X + h * patchRank (ballAt X (r+h) z) X.val.1 := by
  let S := ballAt X (r+h) z
  let H := X.val.1.induce (S : Set V)
  let vac := S.filter fun x => X.val.1.degree x < D
  let loop := (shortCycleSites H h).image Subtype.val
  have sub : (countedSites X h) ∩ ballAt X r z ⊆ vac ∪ loop := by
    intro x hx
    obtain ⟨count,close⟩ := mem_inter.mp hx
    have near := (mem_filter.mp close).2
    rcases (mem_filter.mp count).2 with d | e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,near.trans (Nat.le_add_right _ _)⟩,d⟩)
    obtain ⟨v,hv,eq⟩ := internal_cycle near e
    exact mem_union_right _ (mem_image.mpr ⟨v,hv,eq⟩)
  have bound : vac.card ≤ patchVacancies S X := by
    rw [patchVacancies]
    unfold vac
    rw [card_filter]
    refine sum_le_sum fun x _ => ?_
    split <;> omega
  have conn : H.Connected := ball_inside _ _ _
  have cycles := cycle_cover H conn h
  rw [show Fintype.card (S : Set V) = S.card from Fintype.card_coe S] at cycles
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add bound (card_image_le.trans cycles)))

private def needed (D h : ℕ) := (h*(3*D-5) + 1) / 2

private lemma enough (hh : 3 ≤ h) (X : Network V C D) (z : V)
    (hr : 4 ≤ r) (hrn : r ≤ Fintype.card V)
    (many : needed D h ≤ ((countedSites X h) ∩ ballAt X (2*r) z).card) :
    z ∈ eligibleRoots X ((D+1)^(2*r+h)) := by
  let S := ballAt X (2*r+h) z
  have lower : 4 ≤ S.card := by
    have sub : ballAt X r z ⊆ S := by
      intro u hu
      have := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact hr.trans ((ballAt_lower X hrn z).trans (card_le_card sub))
  have localBound : needed D h ≤ patchVacancies S X + h * patchRank S X.val.1 :=
    many.trans (local_count X h (2*r) z)
  refine mem_filter.mpr ⟨mem_univ _,S,mem_filter.mpr ⟨mem_univ _,by simp⟩,
    ballAt_upper _ _ _,ball_inside _ _ _,lower,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h by omega)
  rw [Nat.mul_add,mul_left_comm h 2]
  have extra := Nat.mul_le_mul_right (patchVacancies S X) (show 2 ≤ h by omega)
  unfold needed at localBound
  omega

private lemma sparse_bound (X : Network V C D) (hh : 3 ≤ h) (hr : 4 ≤ r)
    (hrn : r ≤ Fintype.card V) :
    (countedSites X h).card * r ≤
      (eligibleRoots X ((D+1)^(2*r+h))).card * r + Fintype.card V * needed D h := by
  let E := eligibleRoots X ((D+1)^(2*r+h))
  let I := countedSites X h \ E
  have sparse (x) (hx : x ∈ I) : ((countedSites X h) ∩ ballAt X (2*r) x).card < needed D h :=
    lt_of_not_ge fun large => (mem_sdiff.mp hx).2 (enough hh X x hr hrn large)
  have receive (y : V) : (I.filter fun x => X.val.1.dist x y ≤ r).card ≤ needed D h := by
    by_cases full : (I.filter fun x => X.val.1.dist x y ≤ r).Nonempty
    · obtain ⟨x,hx⟩ := full
      obtain ⟨hi,d⟩ := mem_filter.mp hx
      apply le_trans _ (sparse x hi).le
      apply card_le_card
      intro z hz
      obtain ⟨hz,dist⟩ := mem_filter.mp hz
      have tri := X.property.1.dist_triangle (u := x) (v := y) (w := z)
      rw [dist_comm] at dist
      exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    rw [not_nonempty_iff_eq_empty.mp full,card_empty]
    exact Nat.zero_le _
  have bound : I.card * r ≤ Fintype.card V * needed D h := by
    calc
      _ = ∑ _x ∈ I, r := by simp
      _ ≤ ∑ x ∈ I, (ballAt X r x).card := sum_le_sum (fun x _ => ballAt_lower X hrn x)
      _ = ∑ y, (I.filter fun x => X.val.1.dist x y ≤ r).card := by
        simp only [ballAt,card_filter]
        rw [sum_comm]
      _ ≤ ∑ _y : V, needed D h := sum_le_sum fun y _ => receive y
      _ = _ := by simp
  have sub : countedSites X h ⊆ E ∪ I := by
    intro x hx
    by_cases hit : x ∈ E
    · exact mem_union_left _ hit
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hit⟩)
  have count := Nat.mul_le_mul_right r ((card_le_card sub).trans (card_union_le E I))
  rw [Nat.add_mul] at count
  exact count.trans (Nat.add_le_add_left bound _)

/-- Fix a positive fraction and a short-cycle cutoff before choosing the
    site set or probability law. At least half this expected fraction of
    sites then qualify for marker construction in a bounded patch. -/
theorem eligible_density (C : Type*) [Fintype C] (D h : ℕ) (hh : 3 ≤ h)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m n₀ : ℕ, 4 ≤ n₀ ∧ ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V →
      ∀ π : Network V C D → ℝ, (∀ X, 0 ≤ π X) → (∑ X, π X) = 1 →
      ρ * Fintype.card V ≤ ∑ X, π X * (countedSites X h).card →
      ρ/2 * Fintype.card V ≤ ∑ X, π X * (eligibleRoots X m).card := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2*(needed D h : ℝ)/ρ)
  let r := a+4
  let m := (D+1)^(2*r+h)
  have hr : 4 ≤ r := by unfold r; omega
  have pos : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have bound : 2*(needed D h : ℝ) ≤ (r:ℝ)*ρ :=
    (div_le_iff₀ hρ).mp (ha.le.trans (Nat.cast_le.mpr (Nat.le_add_right a 4)))
  refine ⟨m,r,hr,?_⟩
  intro V _ hn π nonneg prob low
  let n : ℝ := Fintype.card V
  have cost : n * (needed D h : ℝ) ≤ (ρ/2 * n)*r := by
    have nn : 0 ≤ n := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_left bound nn]
  have per (X : Network V C D) :
      (π X * (countedSites X h).card) * r ≤
        (π X * (eligibleRoots X m).card) * r + π X * (n * (needed D h : ℝ)) := by
    rw [mul_assoc,mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (nonneg X)
    dsimp only [n,m]
    exact_mod_cast sparse_bound X hh hr hn
  have all := sum_le_sum (s := univ) fun X _ => per X
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,prob,one_mul] at all
  apply (mul_le_mul_iff_left₀ pos).mp
  change ρ * n ≤ _ at low
  change ρ/2 * n * _ ≤ _
  linarith only [cost,all,mul_le_mul_of_nonneg_right low pos.le]

end
end PhysicsLab.Repair
