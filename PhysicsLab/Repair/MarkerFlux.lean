import PhysicsLab.Repair.MarkerRoutes

/-! Extensive instantaneous flux imbalance from
    positive expected density of pendant-triangle centres. -/

namespace PhysicsLab.Repair

open Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C] {D R r : ℕ}
  {q : Move V C D → ℝ} {hq : ∀ e, 0 < q e}

private lemma start_mass (π : Network V C D → ℝ) (nonneg : ∀ X, 0 ≤ π X)
    (s : PairIndex V C D R 2 r → Journey q hq) (w : ℝ)
    (start : ∀ i, (s i).start = i.1)
    (floor : ∀ i, w ≤ odds (graphChannels q hq) (s i).path) :
    w * (∑ X, π X * (markerPairs X R 2 r).card) ≤
      ∑ i, odds (graphChannels q hq) (s i).path * π (s i).start := by
  calc
    _ = w * ∑ i : PairIndex V C D R 2 r, π i.1 := by
      rw [Fintype.sum_sigma]
      congr 1
      refine sum_congr rfl fun X _ => ?_
      dsimp only
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,mul_comm]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [start]
      exact mul_le_mul_of_nonneg_right (floor i) (nonneg _)

private lemma finish_mass (π : Network V C D → ℝ) (nonneg : ∀ X, 0 ≤ π X)
    (prob : ∑ X, π X = 1) (s : PairIndex V C D R 2 r → Journey q hq)
    (bound : ∀ Y, (univ.filter fun i => (s i).finish = Y).card ≤ Fintype.card V * 6) :
    ∑ i, π (s i).finish ≤ 6 * Fintype.card V := by
  calc
    _ = ∑ Y, ∑ i, if (s i).finish = Y then π Y else 0 := by
      rw [sum_comm]
      simp
    _ ≤ ∑ Y, ((Fintype.card V * 6 : ℕ) : ℝ) * π Y := by
      apply sum_le_sum
      intro Y _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound Y)) (nonneg _)
    _ = _ := by rw [← mul_sum,prob,mul_one,Nat.cast_mul,Nat.cast_ofNat,mul_comm]

/-- The graph instance compares both states of a move componentwise.
    The generic channel bound uses equality decided on the channel itself. -/
private lemma same_count {E : Type*} [DecidableEq E] [BEq E] [LawfulBEq E]
    (e : E) (l : List E) : @List.count E instBEqOfDecidableEq e l = l.count e := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.count_cons,ih,beq_iff_eq]

private lemma gap_cost {n B Λ j : ℝ} (hn : 0 < n) (hb : 0 < B)
    (hl : 0 < Λ) (hj : 0 ≤ j)
    (gap : 7*n ≤ 6*n + B * Real.sqrt (8*(Λ*n)*j)) :
    1/(8*Λ*B^2) * n ≤ j := by
  have one : n ≤ B * Real.sqrt (8*(Λ*n)*j) := by linarith only [gap]
  have sq := pow_le_pow_left₀ hn.le one 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at sq
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_right₀ hn).mp
  convert sq using 1 <;> ring

/-- Positive expected density of pendant-triangle centres forces linear
    imbalance. The threshold and constant are uniform in the site set,
    the permitted rates and the instantaneous law. -/
theorem marker_flux (C : Type*) [Fintype C] (D R : ℕ) (hd : 3 ≤ D)
    {p u U : ℝ} (hp : 0 < p) (hu : 0 < u) (huU : u ≤ U) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ 2 ≤ n₀ ∧
      ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V →
      ∀ (q : Move V C D → ℝ) (hr : ∀ e, u ≤ q e ∧ q e ≤ U),
      ExchangeLocal R q → ∀ π : Network V C D → ℝ,
      (∀ X, 0 ≤ π X) → (∑ X, π X) = 1 →
      p * Fintype.card V ≤ ∑ X, π X * (markerSites X).card →
      c * Fintype.card V ≤ J (graphChannels q (fun e => hu.trans_le (hr e).1)) π := by
  have hU := hu.trans_le huU
  let w := (u/U)^(2*(5*R+20))
  have hw : 0 < w := pow_pos (div_pos hu hU) _
  obtain ⟨r,hradius,many⟩ := marker_pair_count C D R 2 (by decide) hp hw
  let K := 2*r
  let A := 24 * ((D+1)^K * K)
  let B := (A:ℝ) * (U/u)^K / u
  let Λ := 4*U*(D:ℝ)^2*((D:ℝ)+1)
  have hD : 0 < D := lt_of_lt_of_le (by decide) hd
  have hr : 0 < r := lt_of_lt_of_le (by decide) hradius
  have hK : 0 < K := Nat.mul_pos (by decide) hr
  have hA : 0 < A := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hK)
  have hb : 0 < B := div_pos (mul_pos (Nat.cast_pos.mpr hA) (pow_pos (div_pos hU hu) K)) hu
  have hl : 0 < Λ := mul_pos
    (mul_pos (mul_pos (by norm_num) hU) (pow_pos (Nat.cast_pos.mpr hD) 2))
    (add_pos (Nat.cast_pos.mpr hD) one_pos)
  refine ⟨1/(8*Λ*B^2), r, div_pos one_pos (mul_pos (mul_pos (by norm_num) hl) (pow_pos hb 2)), hradius, ?_⟩
  intro V _ hn q rates loc π nonneg prob mean
  have hq : ∀ e, 0 < q e := fun e => hu.trans_le (rates e).1
  let Q := graphChannels q hq
  have hpos : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (hr.trans_le hn)
  have hj : 0 ≤ J Q π := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  obtain ⟨s,spec,outputs,uses⟩ := marker_routes (hq := hq) hu huU rates loc (H := 2) le_rfl r
  have lower := ((many r hr V hn π nonneg prob mean).2 le_rfl).trans
    (start_mass π nonneg s w (fun i => (spec i).2.1) (fun i => (spec i).2.2.2))
  have upper := finish_mass π nonneg prob s outputs
  have visits (e : Move V C D) :
      (∑ i, @List.count _ instBEqOfDecidableEq e (s i).path) ≤ A :=
    (sum_congr rfl (fun i _ => same_count e (s i).path)).le.trans (uses e)
  have path := (path_flux Q nonneg prob (Λ * Fintype.card V)
    (graph_exit_bound q hq hU.le (fun e => (rates e).2)) hu huU rates univ
    (fun i => (s i).start) (fun i => (s i).finish) (fun i => (s i).path)
    K A (fun i _ => (s i).chain)
    (fun i _ => (s i).len.le.trans ((Nat.sub_le _ _).trans (spec i).2.2.1)) visits).2
  exact gap_cost hpos hb hl hj (lower.trans (path.trans (add_le_add upper le_rfl)))

end PhysicsLab.Repair
