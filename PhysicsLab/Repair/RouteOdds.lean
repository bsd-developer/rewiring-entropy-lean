import PhysicsLab.Repair.LocalRates
import Mathlib.Algebra.BigOperators.Intervals

/-! Make the cost of selecting one orientation independent
    of the distance between the two pendant triangles. -/

namespace PhysicsLab.Repair

open Finset

variable {V C : Type*} [Fintype V] {D R : ℕ}
  {q : Move V C D → ℝ} {hq : ∀ e, 0 < q e} {u U : ℝ}

/-- Positions that cannot use the interior comparison in a list of
    length n. The two ends may overlap. -/
private def ends (n M : ℕ) := (range n).filter fun k => k < M ∨ n-1-k < M

private lemma ends_bound (n M : ℕ) : (ends n M).card ≤ 2*M := by
  have sub : ends n M ⊆ range M ∪ Ico (n-M) n := by
    intro k hk
    simp only [ends,mem_filter,mem_range] at hk
    simp only [mem_union,mem_range,mem_Ico]
    omega
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  rw [card_range,Nat.card_Ico]
  omega

private noncomputable def factorAt (q : Move V C D → ℝ) (p : List (Move V C D)) (k : ℕ) :=
  match p[k]? with
  | some e => q e / q (reverseMove e)
  | none => (1 : ℝ)

private lemma factors (p : List (Move V C D)) :
    odds (graphChannels q hq) p = ∏ i ∈ range p.length, factorAt q p i := by
  induction p with
  | nil => simp [odds]
  | cons e p ih =>
    rw [odds,List.length_cons,prod_range_succ',ih,mul_comm]
    have tail : (fun i => factorAt q (e::p) (i+1)) = factorAt q p := by
      funext i
      simp only [factorAt,List.getElem?_cons_succ]
    rw [tail]
    rfl

private lemma floor_factor (hr : ∀ e, u ≤ q e ∧ q e ≤ U)
    (huU : u ≤ U) (hu : 0 < u) (hq : ∀ e, 0 < q e) (p : List (Move V C D)) (k : ℕ) :
    u/U ≤ factorAt q p k := by
  unfold factorAt
  split
  · rename_i e _
    exact div_le_div₀ (hq e).le (hr e).1 (hq _) (hr _).2
  · exact (div_le_one (hu.trans_le huU)).mpr huU

/-- For two actual opposite journeys, endpoint losses cost at most
    2(5R+20) factors per direction. This includes an empty interior. -/
theorem route_odds (hu : 0 < u) (huU : u ≤ U)
    (hr : ∀ e, u ≤ q e ∧ q e ≤ U) (loc : ExchangeLocal R q)
    (s t : Journey q hq) (op : Opposite R s t) :
    (u/U)^(4*(5*R+20)) ≤ odds (graphChannels q hq) s.path *
      odds (graphChannels q hq) t.path ∧
    ((u/U)^(2*(5*R+20)) ≤ odds (graphChannels q hq) s.path ∨
      (u/U)^(2*(5*R+20)) ≤ odds (graphChannels q hq) t.path) := by
  let M := 5*R+20
  let n := s.L-1
  let α := u/U
  have hu' := hu.trans_le huU
  have apos : 0 < α := div_pos hu hu'
  have ale : α ≤ 1 := (div_le_one hu').mpr huU
  have base (k : ℕ) (hk : k ∈ range n) :
      (if k < M ∨ n-1-k < M then α^2 else 1) ≤
        factorAt q s.path k * factorAt q t.path (n-1-k) := by
    rw [mem_range] at hk
    split
    · rw [sq]
      exact mul_le_mul (floor_factor hr huU hu hq _ _) (floor_factor hr huU hu hq _ _)
        apos.le (apos.le.trans (floor_factor hr huU hu hq _ _))
    · rename_i clean
      unfold M n at clean
      unfold n at hk ⊢
      obtain ⟨e,e',h1,h2,_,_,inv⟩ := central_rates loc s t op (k+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h1
      rw [show s.L-(k+1)-1 = s.L-1-1-k by omega] at h2
      simpa only [factorAt,h1,h2] using inv.ge
  have joint : α^(4*M) ≤ odds (graphChannels q hq) s.path * odds (graphChannels q hq) t.path := by
    rw [factors,factors,s.len,t.len,op.length,← prod_range_reflect (factorAt q t.path),
      ← prod_mul_distrib]
    calc
      _ = (α^2)^(2*M) := by rw [← pow_mul,show 2*(2*M) = 4*M by omega]
      _ ≤ (α^2)^(ends n M).card :=
        pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ apos.le ale) (ends_bound n M)
      _ = ∏ k ∈ range n, (if k < M ∨ n-1-k < M then α^2 else 1) := by
        rw [← prod_const,ends,prod_filter]
      _ ≤ _ := prod_le_prod₀ (by intro k _; split <;> positivity) base
  refine ⟨joint,?_⟩
  have pos : 0 < odds (graphChannels q hq) s.path := by
    rw [factors]
    exact prod_pos fun i _ => apos.trans_le (floor_factor hr huU hu hq _ i)
  by_contra! h
  have bad := mul_lt_mul_of_nonneg_of_pos h.1 h.2.le pos.le (pow_pos apos _)
  have sqBound : α^(2*M) * α^(2*M) = α^(4*M) := by
    rw [← pow_add,show 2*M+2*M = 4*M by omega]
  exact (not_lt.mpr joint) (bad.trans_eq sqBound)

end PhysicsLab.Repair
