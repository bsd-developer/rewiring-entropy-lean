import PhysicsLab.Repair.PatchLoad
import PhysicsLab.Repair.MarkerFlux

/-! Apply the path bound to the actual marker routes.
    Positive density of eligible sites forces either positive density
    of marker centres or an extensive cost of imbalance directly. -/

namespace PhysicsLab.Repair

open Finset
open scoped Classical

private lemma list_floor {X E : Type*} (Q : Channels X E) {u U : ℝ}
    (hu : 0 < u) (huU : u ≤ U) (hr : ∀ e, u ≤ Q.rate e ∧ Q.rate e ≤ U)
    (l : List E) (s : ℕ) (hs : l.length ≤ s) : (u/U)^s ≤ odds Q l := by
  have hU := hu.trans_le huU
  have ha := div_pos hu hU
  refine (pow_le_pow_of_le_one ha.le ((div_le_one hU).mpr huU) hs).trans ?_
  clear hs
  induction l with
  | nil => simp [odds]
  | cons e l ih =>
    rw [List.length_cons,pow_succ',odds]
    have he : u/U ≤ Q.rate e / Q.rate (Q.rev e) :=
      div_le_div₀ (Q.positive _).le (hr e).1 (Q.positive _) (hr _).2
    exact mul_le_mul he ih (pow_nonneg ha.le _) (ha.le.trans he)

private lemma channel_count {E : Type*} [DecidableEq E] [BEq E] [LawfulBEq E]
    (e : E) (l : List E) : @List.count E instBEqOfDecidableEq e l = l.count e := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.count_cons,ih,beq_iff_eq]

variable {V C : Type*} [Fintype V] [Fintype C] {D m : ℕ}

private lemma input_mass (π : Network V C D → ℝ) (nonneg : ∀ X, 0 ≤ π X)
    (Q : Channels (Network V C D) (Move V C D))
    (t : ∀ i : RootIndex V C D m, RootRun i) (w : ℝ)
    (low : ∀ i, w ≤ odds Q (t i).trip.path) :
    w * (∑ X, π X * (eligibleRoots X m).card) ≤
      ∑ i, odds Q (t i).trip.path * π i.1 := by
  calc
    _ = w * ∑ i : RootIndex V C D m, π i.1 := by
      rw [Fintype.sum_sigma]
      congr 1
      refine sum_congr rfl fun X _ => ?_
      dsimp only
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,mul_comm]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (low i) (nonneg _)

private lemma output_mass (π : Network V C D → ℝ) (nonneg : ∀ X, 0 ≤ π X)
    (t : ∀ i : RootIndex V C D m, RootRun i)
    (bound : ∀ Y, (univ.filter fun i => (t i).trip.finish = Y).card ≤
      (markerSites Y).card * patchLoad D m) :
    ∑ i, π (t i).trip.finish ≤ (patchLoad D m : ℝ) * ∑ Y, π Y * (markerSites Y).card := by
  calc
    _ = ∑ Y, ∑ i, if (t i).trip.finish = Y then π Y else 0 := by
      rw [sum_comm]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun Y _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (bound Y))
        (nonneg Y)).trans_eq ?_
      rw [Nat.cast_mul]
      ring

private lemma rare_cost {n w p A B Λ j y : ℝ} (hn : 0 < n)
    (hw : 0 < w) (hp : 0 < p) (ha : 0 < A) (hb : 0 < B)
    (hl : 0 < Λ) (hj : 0 ≤ j) (rare : y ≤ w*p/(2*A)*n)
    (gap : w*(p*n) ≤ A*y + B * Real.sqrt (8*(Λ*n)*j)) :
    w^2*p^2/(32*Λ*B^2) * n ≤ j := by
  have rhs : A*y ≤ w*p*n/2 := by
    refine (mul_le_mul_of_nonneg_left rare ha.le).trans_eq ?_
    field_simp
  have lo : w*p*n ≤ 2*B * Real.sqrt (8*(Λ*n)*j) := by linarith only [gap,rhs]
  have sq := pow_le_pow_left₀ (mul_pos (mul_pos hw hp) hn).le lo 2
  rw [mul_pow (2*B),Real.sq_sqrt (by positivity)] at sq
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_right₀ hn).mp
  convert sq using 1 <;> ring

/-- The density hypothesis counts sites in at least one bounded connected
    induced patch satisfying the vacancy and cycle-rank threshold. No patch
    choice, marker count or trajectory information is supplied. -/
theorem eligible_flux (C : Type*) [Fintype C] (D R m : ℕ) (hd : 3 ≤ D)
    {p u U : ℝ} (hp : 0 < p) (hu : 0 < u) (huU : u ≤ U) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ 2 ≤ n₀ ∧
      ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V →
      ∀ (q : Move V C D → ℝ) (hr : ∀ e, u ≤ q e ∧ q e ≤ U),
      ExchangeLocal R q → ∀ π : Network V C D → ℝ,
      (∀ X, 0 ≤ π X) → (∑ X, π X) = 1 →
      p * Fintype.card V ≤ ∑ X, π X * (eligibleRoots X m).card →
      c * Fintype.card V ≤ J (graphChannels q (fun e => hu.trans_le (hr e).1)) π := by
  let s := patchLimit D m
  let A := patchLoad D m
  let w := (u/U)^s
  let B := (A:ℝ) * (U/u)^s / u
  let Λ := 4*U*(D:ℝ)^2*((D:ℝ)+1)
  have hU := hu.trans_le huU
  have hD : 0 < D := lt_of_lt_of_le (by decide) hd
  have hw : 0 < w := pow_pos (div_pos hu hU) _
  have ha : (0:ℝ) < A := Nat.cast_pos.mpr
    (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (by decide)))
  have hb : 0 < B := div_pos (mul_pos ha (pow_pos (div_pos hU hu) s)) hu
  have hl : 0 < Λ := mul_pos
    (mul_pos (mul_pos (by norm_num) hU) (pow_pos (Nat.cast_pos.mpr hD) 2))
    (add_pos (Nat.cast_pos.mpr hD) one_pos)
  have hsmall : 0 < w*p/(2*A) := div_pos (mul_pos hw hp) (mul_pos (by norm_num) ha)
  obtain ⟨c,n₀,hc,hn₀,common⟩ := marker_flux C D R hd hsmall hu huU
  refine ⟨min c (w^2*p^2/(32*Λ*B^2)),n₀,lt_min hc ?_,hn₀,?_⟩
  · exact div_pos (mul_pos (pow_pos hw _) (pow_pos hp _))
      (mul_pos (mul_pos (by norm_num) hl) (pow_pos hb _))
  intro V _ hn q rates loc π nonneg prob mean
  have hn' : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  rcases le_total (w*p/(2*A) * Fintype.card V) (∑ Y, π Y * (markerSites Y).card) with many | few
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le).trans
      (common V hn q rates loc π nonneg prob many)
  have hq : ∀ e, 0 < q e := fun e => hu.trans_le (rates e).1
  let Q := graphChannels q hq
  have hj : 0 ≤ J Q π := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  obtain ⟨t,len,out,uses⟩ := patch_multiplicities V C D m hd
  have low (i) : w ≤ odds Q (t i).trip.path :=
    list_floor Q hu huU rates _ s (len i)
  have lower := (mul_le_mul_of_nonneg_left mean hw.le).trans (input_mass π nonneg Q t w low)
  have upper := output_mass π nonneg t out
  have visits (e : Move V C D) :
      (∑ i, @List.count _ instBEqOfDecidableEq e (t i).trip.path) ≤ A :=
    (sum_congr rfl (fun i _ => channel_count e (t i).trip.path)).le.trans (uses e)
  have path := (path_flux Q nonneg prob (Λ * Fintype.card V)
    (graph_exit_bound q hq hU.le (fun e => (rates e).2)) hu huU rates univ
    (fun i => i.1) (fun i => (t i).trip.finish) (fun i => (t i).trip.path)
    s A (fun i _ => (t i).trip.chain q hq) (fun i _ => len i) visits).2
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le).trans
    (rare_cost hn' hw hp ha hb hl hj few (lower.trans (path.trans (add_le_add upper le_rfl))))

end PhysicsLab.Repair
