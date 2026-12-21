import PhysicsLab.Repair.Views

/-! Count pairs of genuine pendant triangles whose marked
    endpoint maps agree. Auxiliary names for the balls are used only for
    counting, never by the rates. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V C : Type*} [Fintype V] {D R H r : ℕ}

/-- The roles at a marker centre are anchor, other pendant site and
    outside neighbour. The two degree-two sites can be named either way. -/
structure Roles (V : Type*) where
  a : V
  l : V
  mouth : V

structure Marker (G : SimpleGraph V) (b : V) (z : Roles V) : Prop where
  distinct : [b,z.a,z.l,z.mouth].Nodup
  center : ∀ x, G.Adj b x ↔ x = z.a ∨ x = z.l ∨ x = z.mouth
  anchor : ∀ x, G.Adj z.a x ↔ x = b ∨ x = z.l
  pendant : ∀ x, G.Adj z.l x ↔ x = b ∨ x = z.a

def markerSites (X : Network V C D) : Finset V :=
  univ.filter fun b => ∃ z, Marker X.val.1 b z

/-- Use a single choice at each centre, shared by all its possible pairs. -/
def markerRoles (X : Network V C D) (b : V) : Roles V :=
  if h : ∃ z, Marker X.val.1 b z then h.choose else ⟨b,b,b⟩

def MatchedEnds (X : Network V C D) (R : ℕ) (b c : V) : Prop :=
  let y := markerRoles X b
  let z := markerRoles X c
  ∃ f g, EndMap X.val.1 X.val.2 R b y.a y.l y.mouth c z.a z.l z.mouth f g ∧
    EndMap X.val.1 X.val.2 R c z.a z.l z.mouth b y.a y.l y.mouth g f

/-- One representative for each unordered pair, independently of the
    multiplicity of common sites and of shortest paths. -/
def markerPairs (X : Network V C D) (R H r : ℕ) : Finset (V × V) :=
  (markerSites X ×ˢ markerSites X).filter fun e =>
    Fintype.equivFin V e.1 < Fintype.equivFin V e.2 ∧ H ≤ X.val.1.dist e.1 e.2 ∧
    X.val.1.dist e.1 e.2 ≤ 2*r ∧ MatchedEnds X R e.1 e.2

private def zone (X : Network V C D) (r : ℕ) (b : V) : Finset V :=
  univ.filter fun x => X.val.1.dist b x ≤ r

private lemma zone_upper (X : Network V C D) (r : ℕ) (b : V) :
    (zone X r b).card ≤ (D+1)^r := by
  induction r generalizing b with
  | zero =>
    have sub : zone X 0 b ⊆ {b} := by
      intro x hx
      exact mem_singleton.mpr (X.property.1.dist_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero (mem_filter.mp hx).2)).symm
    simpa using card_le_card sub
  | succ r ih =>
    have sub : zone X (r+1) b ⊆ insert b ((X.val.1.neighborFinset b).biUnion (zone X r)) := by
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
      (zone X r) ((D+1)^r) (fun y _ => ih y)
    rw [card_neighborFinset_eq_degree] at bound
    rw [pow_succ',Nat.add_mul,one_mul]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add (bound.trans (Nat.mul_le_mul_right _ (X.property.2 _)))
        (Nat.pow_pos (by omega))))

private lemma zone_lower (X : Network V C D) (hr : r ≤ Fintype.card V) (b : V) :
    r ≤ (zone X r b).card := by
  by_cases h : ∀ x, X.val.1.dist b x ≤ r
  · simpa only [zone, filter_true_of_mem (fun x _ => h x), card_univ] using hr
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

private abbrev Slot (D R : ℕ) := Fin ((D+1)^(4*R+20))

/-- Codes have no dependence on the ambient vertex type or its size. -/
private abbrev Code (C : Type*) (D R : ℕ) :=
  let I := Slot D R
  I × I × I × I × (I → I) × (I → Fin (4*R+21)) × (I → C) × (I → I → Bool)

def typeBudget (C : Type*) [Fintype C] (D R : ℕ) := Fintype.card (Code C D R) + 1

private structure Chart (I : Type) (X : Network V C D) (R : ℕ) (b : V) where
  key : V → I
  read : I → V
  inside : ∀ i, X.val.1.dist b (read i) ≤ 4*R+20
  recover : ∀ x, X.val.1.dist b x ≤ 4*R+20 → read (key x) = x

private def chart (X : Network V C D) (R : ℕ) (b : V) : Chart (Slot D R) X R b := by
  let S := zone X (4*R+20) b
  have hb : b ∈ S := mem_filter.mpr ⟨mem_univ _,by simp⟩
  letI : Nonempty ↥S := ⟨⟨b,hb⟩⟩
  have size : Fintype.card ↥S ≤ Fintype.card (Slot D R) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact zone_upper X _ _
  let e := (Function.Embedding.nonempty_of_card_le size).some
  let pick : V → ↥S := fun x => if h : x ∈ S then ⟨x,h⟩ else ⟨b,hb⟩
  refine ⟨fun x => e (pick x),fun i => (Function.invFun e i).val,
    fun i => (mem_filter.mp (Function.invFun e i).property).2,?_⟩
  intro x hx
  have hx' : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  rw [Function.leftInverse_invFun e.injective]
  simp only [pick,dite_eq_left hx']

private def code (X : Network V C D) (R : ℕ) (b : V) : Code C D R :=
  let m := chart X R b
  let y := markerRoles X b
  (m.key b,m.key y.a,m.key y.l,m.key y.mouth,m.key ∘ m.read,
    fun i => ⟨X.val.1.dist b (m.read i), Nat.lt_succ_of_le (m.inside i)⟩,
    X.val.2 ∘ m.read,fun i j => decide (X.val.1.Adj (m.read i) (m.read j)))

private lemma code_map (X : Network V C D) (b c : V) (hc : c ∈ markerSites X)
    (eq : code X R b = code X R c) :
    EndMap X.val.1 X.val.2 R b (markerRoles X b).a (markerRoles X b).l (markerRoles X b).mouth
      c (markerRoles X c).a (markerRoles X c).l (markerRoles X c).mouth
      ((chart X R c).read ∘ (chart X R b).key) ((chart X R b).read ∘ (chart X R c).key) := by
  have mark : Marker X.val.1 c (markerRoles X c) := by
    have hm := (mem_filter.mp hc).2
    rw [markerRoles,dite_eq_left hm]
    exact hm.choose_spec
  have near (x) (h : X.val.1.Adj c x) : X.val.1.dist c x ≤ 4*R+20 := by
    rw [dist_eq_one_iff_adj.mpr h]
    omega
  simp only [code, Prod.mk.injEq] at eq
  obtain ⟨cent,anc,pend,mouth,key,dep,col,adj⟩ := eq
  constructor
  · rw [Function.comp_apply,cent]
    exact (chart X R c).recover _ (by simp)
  · rw [Function.comp_apply,anc]
    exact (chart X R c).recover _ (near _ ((mark.center _).mpr (.inl rfl)))
  · rw [Function.comp_apply,pend]
    exact (chart X R c).recover _ (near _ ((mark.center _).mpr (.inr (.inl rfl))))
  · rw [Function.comp_apply,mouth]
    exact (chart X R c).recover _ (near _ ((mark.center _).mpr (.inr (.inr rfl))))
  · intro x hx
    have e := congrFun key ((chart X R b).key x)
    simp only [Function.comp_apply,(chart X R b).recover x hx] at e
    simp only [Function.comp_apply,← e,(chart X R b).recover x hx]
  · intro x hx
    have e := congrArg Fin.val (congrFun dep ((chart X R b).key x))
    simpa only [Function.comp_apply,(chart X R b).recover x hx] using e.symm
  · intro x hx
    simpa only [Function.comp_apply,(chart X R b).recover x hx] using
      (congrFun col ((chart X R b).key x)).symm
  · intro x y hx hy
    have e := congrFun (congrFun adj ((chart X R b).key x)) ((chart X R b).key y)
    simpa only [Function.comp_apply,(chart X R b).recover x hx,
      (chart X R b).recover y hy,decide_eq_decide] using e

variable {A I : Type*} [Fintype I] [DecidableEq I]

private def hits (S : Finset A) (bag : A → Finset I) :=
  (S ×ˢ S).filter fun e => (bag e.1 ∩ bag e.2).Nonempty

/-- Count repeated incidences, then discard the multiplicity of the shared
    site. At most r certificates can name a given ordered pair. -/
private lemma collisions (S : Finset A) (bag : A → Finset I)
    (size : ∀ b, (bag b).card = r) (hr : 0 < r) :
    r * S.card ^ 2 ≤ Fintype.card I * (hits S bag).card := by
  let occ := fun b z => if z ∈ bag b then 1 else (0 : ℕ)
  have total (b) : ∑ z, occ b z = r := by
    simp only [occ,sum_boole,Nat.cast_id]
    rw [show univ.filter (fun z => z ∈ bag b) = bag b by ext; simp,size]
  let c := fun z => ∑ b ∈ S, occ b z
  have mass : ∑ z, c z = S.card*r := by
    unfold c
    rw [sum_comm]
    simp only [total,sum_const,smul_eq_mul]
  have bound (e : A × A) :
      ∑ z, occ e.1 z * occ e.2 z ≤
        if (bag e.1 ∩ bag e.2).Nonempty then r else 0 := by
    split
    · rw [← total e.1]
      apply sum_le_sum
      intro z _
      simp only [occ]
      split_ifs <;> simp
    · rename_i h
      apply le_of_eq
      apply sum_eq_zero
      intro z _
      by_cases hz : z ∈ bag e.1
      · have no : z ∉ bag e.2 := fun hz' => h ⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩
        simp [occ,no]
      · simp [occ,hz]
  have second : ∑ z, c z ^ 2 ≤ (hits S bag).card * r := by
    calc
      _ = ∑ z, ∑ e ∈ S ×ˢ S, occ e.1 z * occ e.2 z := by
        apply sum_congr rfl
        intro z _
        rw [sq,sum_product]
        unfold c
        rw [sum_mul_sum]
      _ = ∑ e ∈ S ×ˢ S, ∑ z, occ e.1 z * occ e.2 z := sum_comm
      _ ≤ ∑ e ∈ S ×ˢ S, if (bag e.1 ∩ bag e.2).Nonempty then r else 0 :=
        sum_le_sum fun e _ => bound e
      _ = _ := by rw [← sum_filter,sum_const,smul_eq_mul,hits]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℕ)) c
  simp only [one_pow,one_mul,sum_const,smul_eq_mul,mul_one,card_univ,mass] at cs
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    _ = (S.card*r)^2 := by ring
    _ ≤ _ := cs
    _ ≤ _ := Nat.mul_le_mul_left _ second
    _ = _ := by ring

private lemma close_count (X : Network V C D) (H : ℕ) :
    ((univ : Finset (V × V)).filter (fun e => X.val.1.dist e.1 e.2 < H)).card ≤
      Fintype.card V * (D+1)^(H-1) := by
  rw [← univ_product_univ,card_filter,sum_product]
  apply (sum_le_card_nsmul _ _ _ ?_).trans
  · rw [card_univ,smul_eq_mul]
  · intro b _
    rw [← card_filter]
    apply le_trans _ (zone_upper X (H-1) b)
    apply card_le_card
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,Nat.le_sub_one_of_lt (mem_filter.mp hc).2⟩

variable [Fintype C]

private lemma pair_bound (X : Network V C D) (R H : ℕ) (hh : 0 < H)
    (hr : 0 < r) (hrn : r ≤ Fintype.card V) :
    r * (markerSites X).card ^ 2 ≤
      Fintype.card V * typeBudget C D R *
        (Fintype.card V * (D+1)^(H-1) + 2 * (markerPairs X R H r).card) := by
  choose sites sub count using fun b => le_card_iff_exists_subset_card.mp (zone_lower X hrn b)
  let bag := fun b => (sites b).image (fun x => (x,code X R b))
  have size (b) : (bag b).card = r := by
    unfold bag
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),count]
  let P := markerPairs X R H r
  let close := (univ : Finset (V × V)).filter fun e => X.val.1.dist e.1 e.2 < H
  have cover : hits (markerSites X) bag ⊆ close ∪ (P ∪ P.image Prod.swap) := by
    rintro ⟨b,c⟩ he
    obtain ⟨hbc,z,hz⟩ := mem_filter.mp he
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    obtain ⟨xb,hxb,rfl⟩ := mem_image.mp (mem_inter.mp hz).1
    obtain ⟨xc,hxc,h⟩ := mem_image.mp (mem_inter.mp hz).2
    obtain ⟨rfl,eq⟩ := Prod.mk.inj h
    have near : X.val.1.dist b c ≤ 2*r := by
      have hb' := (mem_filter.mp (sub b hxb)).2
      have hc' := (mem_filter.mp (sub c hxc)).2
      have tri := X.property.1.dist_triangle (u := b) (v := xc) (w := c)
      rw [SimpleGraph.dist_comm (u := xc) (v := c)] at tri
      omega
    by_cases hd : X.val.1.dist b c < H
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hd⟩)
    have ne : Fintype.equivFin V b ≠ Fintype.equivFin V c := by
      intro e
      rw [(Fintype.equivFin V).injective e,SimpleGraph.dist_self] at hd
      exact hd hh
    apply mem_union_right
    rcases ne.lt_or_gt with lt | gt
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc⟩,lt,le_of_not_gt hd,near,
        _,_,code_map X b c hc eq.symm,code_map X c b hb eq⟩)
    · rw [SimpleGraph.dist_comm] at near hd
      apply mem_union_right
      exact mem_image.mpr ⟨(c,b),mem_filter.mpr ⟨mem_product.mpr ⟨hc,hb⟩,
        gt,le_of_not_gt hd,near,_,_,code_map X c b hb eq,code_map X b c hc eq.symm⟩,rfl⟩
  refine (collisions _ bag size hr).trans (Nat.mul_le_mul ?_ ?_)
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · refine (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (close_count X H) ?_))
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

private lemma average_pairs (R H : ℕ) (hh : 0 < H) (hr : 0 < r) (hrn : r ≤ Fintype.card V)
    (π : Network V C D → ℝ) (nonneg : ∀ X, 0 ≤ π X) (prob : ∑ X, π X = 1)
    {p : ℝ} (hp : 0 < p)
    (mean : p * Fintype.card V ≤ ∑ X, π X * (markerSites X).card) :
    (Fintype.card V : ℝ) * (r * p^2 / typeBudget C D R - ((D:ℝ)+1)^(H-1)) / 2 ≤
      ∑ X, π X * (markerPairs X R H r).card := by
  let n : ℝ := Fintype.card V
  let t : ℝ := typeBudget C D R
  let B := ((D:ℝ)+1)^(H-1)
  let m : Network V C D → ℝ := fun X => (markerSites X).card
  let P : Network V C D → ℝ := fun X => (markerPairs X R H r).card
  let E := ∑ X, π X * P X
  have hn : 0 < n := Nat.cast_pos.mpr (hr.trans_le hrn)
  have ht : 0 < t := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hm : (p*n)^2 ≤ ∑ X, π X * (m X)^2 := by
    calc
      _ = 2*(p*n)*(p*n) - (p*n)^2*1 := by ring
      _ ≤ 2*(p*n)*(∑ X, π X * m X) - (p*n)^2*(∑ X, π X) := by
        rw [prob]
        exact sub_le_sub (mul_le_mul_of_nonneg_left mean
          (mul_nonneg (by norm_num) (mul_pos hp hn).le)) le_rfl
      _ = ∑ X, (2*(p*n)*(π X * m X) - (p*n)^2 * π X) := by
        rw [sum_sub_distrib,← mul_sum,← mul_sum]
      _ ≤ _ := by
        apply sum_le_sum
        intro X _
        linarith only [mul_nonneg (nonneg X) (sq_nonneg (m X - p*n))]
  have total : (r:ℝ)*(p*n)^2 ≤ n*t*(n*B+2*E) := by
    calc
      _ ≤ (r:ℝ) * ∑ X, π X * (m X)^2 := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = ∑ X, π X * ((r:ℝ) * (m X)^2) := by
        rw [mul_sum]
        exact sum_congr rfl fun X _ => mul_left_comm _ _ _
      _ ≤ ∑ X, π X * (n*t*(n*B+2*P X)) := by
        apply sum_le_sum
        intro X _
        apply mul_le_mul_of_nonneg_left _ (nonneg X)
        unfold m P n t B
        exact_mod_cast pair_bound X R H hh hr hrn
      _ = n*t*(n*B+2*E) := by
        have row (X) : π X * (n*t*(n*B+2*P X)) =
            n*t*(n*B)*π X + n*t*2*(π X * P X) := by ring
        simp_rw [row]
        rw [sum_add_distrib,← mul_sum,← mul_sum,prob]
        unfold E
        ring
  change n * (r*p^2/t - B) / 2 ≤ E
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add]
  apply (div_le_iff₀ ht).mpr
  apply (mul_le_mul_iff_right₀ hn).mp
  convert total using 1 <;> ring

/-- F3. Given any fixed positive marker density and rate-product floor,
    choose a threshold radius before the ambient vertex type, network size
    or probability law. Each pair supplies one possible journey index.
    Above the threshold, the weighted count exceeds the 6n output cost
    by at least n. No rates, journeys or favourable directions are assumed. -/
theorem marker_pair_count (C : Type*) [Fintype C] (D R H : ℕ) (hh : 0 < H)
    {p w : ℝ} (hp : 0 < p) (hw : 0 < w) :
    ∃ r₀ : ℕ, H ≤ r₀ ∧ ∀ r : ℕ, 0 < r → ∀ (V : Type*) [Fintype V],
      r ≤ Fintype.card V → ∀ π : Network V C D → ℝ,
      (∀ X, 0 ≤ π X) → (∑ X, π X) = 1 →
      p * Fintype.card V ≤ ∑ X, π X * (markerSites X).card →
      let E := ∑ X, π X * (markerPairs X R H r).card
      (Fintype.card V : ℝ) * (r*p^2/typeBudget C D R - ((D:ℝ)+1)^(H-1)) / 2 ≤ E ∧
      (r₀ ≤ r → 7 * Fintype.card V ≤ w * E) := by
  let B := ((D:ℝ)+1)^(H-1)
  let t : ℝ := typeBudget C D R
  have ht : 0 < t := Nat.cast_pos.mpr (Nat.succ_pos _)
  obtain ⟨s,hs⟩ := exists_nat_gt ((B+14/w)*t/p^2)
  refine ⟨max H s, le_max_left _ _, ?_⟩
  intro r hr V _ hrn π nonneg prob mean E
  have low := average_pairs R H hh hr hrn π nonneg prob hp mean
  refine ⟨low,?_⟩
  intro big
  have sz : 14/w ≤ (r:ℝ)*p^2/t-B := by
    rw [le_sub_iff_add_le,add_comm,le_div_iff₀ ht]
    exact (div_le_iff₀ (pow_pos hp 2)).mp (hs.le.trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans big)))
  apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 2)).mp
  calc
    _ = (Fintype.card V : ℝ) * 14 := by ring
    _ ≤ (Fintype.card V : ℝ) * (w * ((r:ℝ)*p^2/t-B)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀' hw).mp sz) (by positivity)
    _ = w * ((Fintype.card V : ℝ) * ((r:ℝ)*p^2/t-B) / 2) * 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low hw.le) (by norm_num)

end
end PhysicsLab.Repair
