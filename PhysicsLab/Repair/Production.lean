import PhysicsLab.Repair.PathFlux
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.ENNReal.BigOperators

/-! Transfer the proposed extensive lower bound on J
    to the entropy production of the same physical reverse pairs. -/

namespace PhysicsLab.Repair

open scoped ENNReal

/-- Contribution of one pair. The logarithm is used only at positive flux. -/
noncomputable def pairProduction (f g : ℝ) : ℝ≥0∞ :=
  if 0 < f ∧ 0 < g then ENNReal.ofReal ((f - g) * Real.log (f / g))
  else if f = 0 ∧ g = 0 then 0 else ⊤

variable {X E : Type*} (Q : Channels X E) [Fintype E]

/-- Entropy production in nats per unit time, counting both directions
    with weight one half. -/
noncomputable def production (π : X → ℝ) : ℝ≥0∞ :=
  (∑ e, pairProduction (flux Q π e) (flux Q π (Q.rev e))) / 2

private lemma ordered_log {f g : ℝ} (hg : 0 < g) (h : g ≤ f) :
    4 * (Real.sqrt f - Real.sqrt g)^2 ≤ (f - g) * Real.log (f/g) := by
  have hf := hg.trans_le h
  have ha := Real.sqrt_pos.mpr hf
  have hb := Real.sqrt_pos.mpr hg
  have hd := sub_nonneg.mpr (Real.sqrt_le_sqrt h)
  have hs := add_pos ha hb
  let t := (Real.sqrt f - Real.sqrt g) / (Real.sqrt f + Real.sqrt g)
  have ht : t < 1 := (div_lt_one hs).mpr (by linarith only [hb])
  have heq : (1 + t) / (1 - t) = Real.sqrt f / Real.sqrt g := by
    rw [div_eq_div_iff (sub_pos.mpr ht).ne' hb.ne']
    unfold t
    field_simp
    ring
  have hl := Real.sum_range_le_log_div (div_nonneg hd hs.le) ht 1
  change ∑ i ∈ Finset.range 1, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ≤
    1 / 2 * Real.log ((1 + t) / (1 - t)) at hl
  rw [heq, Real.log_div ha.ne' hb.ne', Real.log_sqrt hf.le, Real.log_sqrt hg.le] at hl
  simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at hl
  have hl' : 4 * t ≤ Real.log (f/g) := by
    rw [Real.log_div hf.ne' hg.ne']
    linarith only [hl]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr h))
  have hdiff : f - g = (Real.sqrt f + Real.sqrt g) * (Real.sqrt f - Real.sqrt g) := by
    rw [← sq_sub_sq, Real.sq_sqrt hf.le, Real.sq_sqrt hg.le]
  rw [hdiff]
  unfold t
  apply le_of_eq
  field_simp

private lemma pair_lower (f g : ℝ) :
    ENNReal.ofReal (4 * (Real.sqrt f - Real.sqrt g)^2) ≤ pairProduction f g := by
  unfold pairProduction
  split
  · rename_i h
    apply ENNReal.ofReal_le_ofReal
    rcases le_total g f with hgf | hfg
    · exact ordered_log h.2 hgf
    · have h' := ordered_log h.1 hfg
      rw [Real.log_div h.2.ne' h.1.ne'] at h'
      rw [Real.log_div h.1.ne' h.2.ne', ← neg_sub g f,
        ← neg_sub (Real.log g) (Real.log f), neg_mul_neg, ← neg_sub (Real.sqrt g), neg_sq]
      exact h'
  · split
    · rename_i h
      simp [h.1, h.2]
    · exact le_top

/-- The lower bound includes zero-mass states. Production is infinite exactly
    when some oriented channel has positive flux and its reverse has zero. -/
theorem entropy_production {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) :
    ENNReal.ofReal (4 * J Q π) ≤ production Q π ∧
    (production Q π = ⊤ ↔ ∃ e, 0 < flux Q π e ∧ flux Q π (Q.rev e) = 0) := by
  have hn (e : E) : 0 ≤ flux Q π e := mul_nonneg (hπ _) (Q.positive e).le
  unfold production
  constructor
  · unfold J
    rw [← mul_div_assoc, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
        (fun i _ => mul_nonneg (by norm_num) (sq_nonneg _))]
    exact ENNReal.div_le_div_right (Finset.sum_le_sum
      fun e _ => pair_lower (flux Q π e) (flux Q π (Q.rev e))) _
  · rw [ENNReal.div_eq_top]
    simp only [OfNat.ofNat_ne_zero, and_false, false_or, ENNReal.ofNat_ne_top, ne_eq,
      not_false_eq_true, and_true, ENNReal.sum_eq_top, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he⟩
      unfold pairProduction at he
      split at he
      · exact (ENNReal.ofReal_ne_top he).elim
      · rename_i h
        split at he
        · exact (ENNReal.zero_ne_top he).elim
        · rename_i h'
          rcases (hn e).eq_or_lt with hz | hp
          · refine ⟨Q.rev e, lt_of_le_of_ne (hn _) (fun hh => h' ⟨hz.symm, hh.symm⟩), ?_⟩
            rw [Q.reverse_reverse e, hz]
          · exact ⟨e, hp, le_antisymm (le_of_not_gt (fun hh => h ⟨hp, hh⟩)) (hn _)⟩
    · rintro ⟨e, hp, hz⟩
      exact ⟨e, by simp [pairProduction, hz, hp.ne']⟩

end PhysicsLab.Repair
