import PhysicsLab.Repair.EligibleDensity
import PhysicsLab.Repair.EligibleFlux
import PhysicsLab.Repair.Production

/-! Theorem F for the complete family of classical graph edits. -/

namespace PhysicsLab.Repair

open scoped Classical ENNReal

/-- A positive expected density of sites with a vacant slot or on a short
    simple cycle forces extensive imbalance and entropy production. The
    constants precede the site set, the rates and the instantaneous law.
    Channels are ordered state pairs and reversal swaps their endpoints. -/
theorem theorem_f (C : Type*) [Fintype C] (D R h : ℕ) (hd : 3 ≤ D) (hh : 3 ≤ h)
    {ρ u U : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (huU : u ≤ U) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ 4 ≤ n₀ ∧
      ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V →
      ∀ (q : Move V C D → ℝ) (hr : ∀ e, u ≤ q e ∧ q e ≤ U),
      ExchangeLocal R q → ∀ π : Network V C D → ℝ,
      (∀ X, 0 ≤ π X) → (∑ X, π X) = 1 →
      ρ * Fintype.card V ≤ ∑ X, π X * (countedSites X h).card →
      let Q := graphChannels q (fun e => hu.trans_le (hr e).1)
      c * Fintype.card V ≤ J Q π ∧
      ENNReal.ofReal (4 * J Q π) ≤ production Q π ∧
      ENNReal.ofReal (4 * c * Fintype.card V) ≤ production Q π ∧
      (production Q π = ⊤ ↔ ∃ e, 0 < flux Q π e ∧ flux Q π (Q.rev e) = 0) := by
  obtain ⟨m,n₁,h₁,density⟩ := eligible_density C D h hh hρ
  obtain ⟨c,n₂,hc,_,cost⟩ := eligible_flux C D R m hd (half_pos hρ) hu huU
  refine ⟨c,max n₁ n₂,hc,h₁.trans (le_max_left _ _),?_⟩
  intro V _ hn q rates loc π nonneg prob counted
  have enough := density V ((le_max_left _ _).trans hn) π nonneg prob counted
  have bound := cost V ((le_max_right _ _).trans hn) q rates loc π nonneg prob enough
  let Q := graphChannels q (fun e => hu.trans_le (rates e).1)
  obtain ⟨lower,infinite⟩ := entropy_production Q nonneg
  refine ⟨bound,lower,?_,infinite⟩
  rw [mul_assoc]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left bound (by norm_num))).trans lower

end PhysicsLab.Repair
