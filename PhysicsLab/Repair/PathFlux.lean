import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The transport estimate used twice in the classical
    graph repair argument. Each index is one oriented physical channel. -/

namespace PhysicsLab.Repair

/-- Reverse pairs are fixed before evaluating fluxes. Parallel physical
    channels may have the same initial and final states. -/
structure Channels (X E : Type*) where
  src : E → X
  rev : Equiv.Perm E
  reverse_reverse : Function.Involutive rev
  rate : E → ℝ
  positive : ∀ e, 0 < rate e

variable {X E : Type*} (Q : Channels X E)

def Channels.dst (e : E) := Q.src (Q.rev e)

def flux (π : X → ℝ) (e : E) : ℝ := π (Q.src e) * Q.rate e

def imbalance (π : X → ℝ) (e : E) : ℝ := |flux Q π e - flux Q π (Q.rev e)|

/-- Half the directed sum counts each pair once. -/
noncomputable def J [Fintype E] (π : X → ℝ) : ℝ :=
  (∑ e, (Real.sqrt (flux Q π e) - Real.sqrt (flux Q π (Q.rev e))) ^ 2) / 2

/-- A path in the full state space. No simplicity or disjointness requirement. -/
inductive Chain : X → List E → X → Prop
  | nil (x : X) : Chain x [] x
  | cons {z : X} {tail : List E} (e : E) (h : Chain (Q.dst e) tail z) :
      Chain (Q.src e) (e :: tail) z

noncomputable def odds : List E → ℝ
  | [] => 1
  | e :: rest => Q.rate e / Q.rate (Q.rev e) * odds rest

variable [Fintype E] [DecidableEq E] {π : X → ℝ} {u U : ℝ}

omit [DecidableEq E] in
private lemma oriented_bound [Fintype X] [DecidableEq X]
    (hπ : ∀ x, 0 ≤ π x) (hprob : ∑ x, π x = 1) (L : ℝ)
    (hrow : ∀ x, (∑ e, if Q.src e = x then Q.rate e else 0) ≤ L) :
    ∑ e, imbalance Q π e ≤ Real.sqrt (8 * L * J Q π) := by
  have hmass : ∑ e, flux Q π e ≤ L := by
    calc
      _ = ∑ x, π x * ∑ e, if Q.src e = x then Q.rate e else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
        simp [mul_ite, flux]
      _ ≤ ∑ x, π x * L :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hπ x)
      _ = L := by rw [← Finset.sum_mul, hprob, one_mul]
  let a := fun e => Real.sqrt (flux Q π e)
  have hs (e : E) : a e ^ 2 = flux Q π e :=
    Real.sq_sqrt (mul_nonneg (hπ _) (Q.positive _).le)
  have hp : ∑ e, (a e + a (Q.rev e)) ^ 2 ≤ 4 * L := by
    calc
      _ ≤ ∑ e, 2 * (flux Q π e + flux Q π (Q.rev e)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← hs e, ← hs (Q.rev e)]
        nlinarith only [sq_nonneg (a e - a (Q.rev e))]
      _ ≤ 4 * L := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp Q.rev (flux Q π)]
        linarith only [hmass]
  have hi (e : E) : imbalance Q π e = |a e - a (Q.rev e)| * (a e + a (Q.rev e)) := by
    unfold imbalance
    rw [← hs e, ← hs (Q.rev e), sq_sub_sq, abs_mul,
      abs_of_nonneg (show 0 ≤ a e + a (Q.rev e) from
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_comm]
  simp_rw [hi]
  apply Real.le_sqrt_of_sq_le
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun e => |a e - a (Q.rev e)|) (fun e => a e + a (Q.rev e))).trans ?_
  simp_rw [sq_abs]
  apply (mul_le_mul_of_nonneg_left hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
  unfold J a
  exact le_of_eq (by ring)

private lemma path_bound (hu : 0 < u) (huU : u ≤ U)
    (hr : ∀ e, u ≤ Q.rate e ∧ Q.rate e ≤ U)
    {x z : X} {l : List E} (h : Chain Q x l z) :
    (0 ≤ odds Q l ∧ odds Q l ≤ (U/u)^l.length) ∧
    odds Q l * π x ≤ π z + (U/u)^l.length / u *
      ∑ e, (l.count e : ℝ) * imbalance Q π e := by
  have hU := hu.trans_le huU
  have hratio : 1 ≤ U/u := (one_le_div hu).mpr huU
  induction h with
  | nil x => simp [odds]
  | @cons z tail e _ ih =>
    have hrp := Q.positive (Q.rev e)
    have hq : Q.rate e / Q.rate (Q.rev e) ≤ U / u :=
      div_le_div₀ hU.le (hr e).2 hu (hr (Q.rev e)).1
    have hw : odds Q tail ≤ (U/u)^(tail.length + 1) :=
      ih.1.2.trans (pow_le_pow_right₀ hratio (Nat.le_succ _))
    have herr : Q.rate e / Q.rate (Q.rev e) * π (Q.src e) ≤
        π (Q.dst e) + imbalance Q π e / u := by
      calc
        _ = π (Q.dst e) + (flux Q π e - flux Q π (Q.rev e)) / Q.rate (Q.rev e) := by
          unfold flux Channels.dst
          field_simp
          ring
        _ ≤ _ := add_le_add le_rfl
          (div_le_div₀ (abs_nonneg _) (le_abs_self _) hu (hr (Q.rev e)).1)
    have hc : (∑ d, ((e :: tail).count d : ℝ) * imbalance Q π d) =
        (∑ d, (tail.count d : ℝ) * imbalance Q π d) + imbalance Q π e := by
      simp [List.count_cons, add_mul, Finset.sum_add_distrib, ite_mul]
    rw [List.length_cons, odds, hc]
    refine ⟨⟨mul_nonneg (div_nonneg (Q.positive e).le hrp.le) ih.1.1, ?_⟩, ?_⟩
    · rw [pow_succ']
      exact mul_le_mul hq ih.1.2 ih.1.1 (div_nonneg hU.le hu.le)
    rw [mul_comm _ (odds Q tail), mul_assoc, mul_add, ← add_assoc]
    apply (mul_le_mul_of_nonneg_left herr ih.1.1).trans
    rw [mul_add, ← mul_div_assoc, mul_comm (odds Q tail) (imbalance Q π e),
      mul_div_assoc, mul_comm (imbalance Q π e)]
    refine add_le_add (ih.2.trans (add_le_add le_rfl ?_)) ?_
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ hratio (Nat.le_succ _)) hu.le)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw hu.le) (abs_nonneg _)

/-- F2 for the selected channels. An index can denote the same path as another
    index. The bound A counts all uses of an oriented channel, including
    repetitions on one path. For the graph application take L = Λ n. -/
theorem path_flux [Fintype X] [DecidableEq X]
    (hπ : ∀ x, 0 ≤ π x) (hprob : ∑ x, π x = 1) (L : ℝ)
    (hrow : ∀ x, (∑ e, if Q.src e = x then Q.rate e else 0) ≤ L)
    (hu : 0 < u) (huU : u ≤ U) (hr : ∀ e, u ≤ Q.rate e ∧ Q.rate e ≤ U)
    {ι : Type*} (I : Finset ι) (start finish : ι → X) (route : ι → List E)
    (s A : ℕ) (hc : ∀ i ∈ I, Chain Q (start i) (route i) (finish i))
    (hs : ∀ i ∈ I, (route i).length ≤ s)
    (hA : ∀ e, ∑ i ∈ I, (route i).count e ≤ A) :
    (∑ e, imbalance Q π e ≤ Real.sqrt (8 * L * J Q π)) ∧
    (∑ i ∈ I, odds Q (route i) * π (start i)) ≤
      (∑ i ∈ I, π (finish i)) + A * (U/u)^s / u * Real.sqrt (8 * L * J Q π) := by
  have hb := oriented_bound Q hπ hprob L hrow
  refine ⟨hb, ?_⟩
  let b := (U/u)^s / u
  have hU := hu.trans_le huU
  have hbn : 0 ≤ b := by unfold b; positivity
  let err := fun i => ∑ e, ((route i).count e : ℝ) * imbalance Q π e
  have hsingle (i) (hi : i ∈ I) :
      odds Q (route i) * π (start i) ≤ π (finish i) + b * err i := by
    refine (path_bound Q (π := π) hu huU hr (hc i hi)).2.trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ ((one_le_div hu).mpr huU) (hs i hi)) hu.le)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
  have htotal : ∑ i ∈ I, err i ≤ A * Real.sqrt (8 * L * J Q π) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg A))
    unfold err
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hA e)) (abs_nonneg _)
  refine (Finset.sum_le_sum hsingle).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left htotal hbn).trans ?_)
  unfold b
  exact le_of_eq (by ring)

end PhysicsLab.Repair
