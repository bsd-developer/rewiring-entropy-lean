import PhysicsLab.Repair.MarkerPairs
import PhysicsLab.Repair.RouteOdds

/-! Construct both transports for each counted pair.
    Only one of the two journeys contributes to the flux sum. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V C : Type*} {D R H r : ℕ} {G : SimpleGraph V} {b c : V}

/-- Rail position zero is the mobile end's pendant neighbour, while
    the shortest path itself starts at the centre. -/
private def railAt (p : G.Walk b c) (z : Roles V) (i : ℕ) : V :=
  if i = 0 then z.l else p.getVert i

private lemma through_mouth (conn : G.Connected) (p : G.Walk b c)
    (len : p.length = G.dist b c) (long : 2 ≤ p.length) {z : Roles V}
    (mark : Marker G b z) :
    Rail G b z.a (railAt p z) p.length ∧ railAt p z 1 = z.mouth ∧
    railAt p z p.length = c := by
  have depth (i) (hi : i ≤ p.length) : G.dist b (p.getVert i) = i := by
    have l := dist_le (p.take i)
    have u := dist_le (p.drop i)
    rw [p.take_length,inf_eq_left.mpr hi] at l
    rw [p.drop_length] at u
    have tri := conn.dist_triangle (u := b) (v := p.getVert i) (w := c)
    omega
  have d2 := depth 2 long
  have adj : G.Adj b (p.getVert 1) := by
    simpa only [Walk.getVert_zero,Nat.zero_add] using
      p.adj_getVert_succ (show 0 < p.length by omega)
  have step : G.Adj (p.getVert 1) (p.getVert 2) :=
    p.adj_getVert_succ (show 1 < p.length by omega)
  have da := dist_eq_one_iff_adj.mpr ((mark.center _).mpr (.inl rfl))
  have dl := dist_eq_one_iff_adj.mpr ((mark.center _).mpr (.inr (.inl rfl)))
  have mouth : p.getVert 1 = z.mouth := by
    rcases (mark.center _).mp adj with hit | hit | hit
    · rw [hit,mark.anchor] at step
      rcases step with e | e
      · rw [e,SimpleGraph.dist_self] at d2
        omega
      · rw [e,dl] at d2
        omega
    · rw [hit,mark.pendant] at step
      rcases step with e | e
      · rw [e,SimpleGraph.dist_self] at d2
        omega
      · rw [e,da] at d2
        omega
    · exact hit
  have one : railAt p z 1 = z.mouth := by simpa [railAt] using mouth
  have far (i) (h : 2 ≤ i) (hi : i ≤ p.length) :
      b ≠ p.getVert i ∧ z.a ≠ p.getVert i ∧ z.l ≠ p.getVert i := by
    have d := depth i hi
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rw [← e,SimpleGraph.dist_self] at d
      omega
    · rw [← e,da] at d
      omega
    · rw [← e,dl] at d
      omega
  have nd := mark.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
    or_false,and_true] at nd
  have avoid (i) (lo : 0 < i) (hi : i ≤ p.length) :
      b ≠ railAt p z i ∧ z.a ≠ railAt p z i ∧ z.l ≠ railAt p z i := by
    by_cases h : i = 1
    · rw [h,one]
      exact ⟨nd.1.2.2,nd.2.1.2,nd.2.2.1⟩
    · rw [railAt,ite_eq_right lo.ne']
      exact far i (by omega) hi
  refine ⟨⟨by omega,?_,?_,?_,mark.anchor,mark.pendant,?_⟩,one,?_⟩
  · intro i hi j hj e
    change i ≤ p.length at hi
    change j ≤ p.length at hj
    by_cases iz : i = 0
    · subst i
      by_contra neq
      exact (avoid j (Nat.pos_of_ne_zero (Ne.symm neq)) hj).2.2 e
    by_cases jz : j = 0
    · subst j
      exact ((avoid i (Nat.pos_of_ne_zero iz) hi).2.2 e.symm).elim
    rw [railAt,railAt,ite_eq_right iz,ite_eq_right jz] at e
    exact (p.isPath_of_length_eq_dist len).getVert_injOn hi hj e
  · intro i hi
    by_cases iz : i = 0
    · subst i
      exact ⟨nd.1.2.1,nd.2.1.1⟩
    have ok := avoid i (Nat.pos_of_ne_zero iz) hi
    exact ⟨ok.1,ok.2.1⟩
  · rw [one]
    exact mark.center
  · intro i lo hi
    simpa only [railAt,ite_eq_right (show i ≠ 0 by omega),ite_eq_right (Nat.succ_ne_zero i)] using
      p.adj_getVert_succ hi
  · rw [railAt,ite_eq_right (by omega),p.getVert_length]

variable [Fintype V] {q : Move V C D → ℝ} {hq : ∀ e, 0 < q e}

/-- An index exists only for an actual input and a counted unordered pair.
    The type can be empty. -/
abbrev PairIndex (V C : Type*) [Fintype V] (D R H r : ℕ) :=
  Σ X : Network V C D, ↥(markerPairs X R H r)

/-- The sorted pair determines the two starting centres. Transport may
    select either traveller. Both journeys use the same original input. -/
def RepresentsPair (i : PairIndex V C D R H r) (s : Journey q hq) : Prop :=
  ∃ l d : Journey q hq, Opposite R l d ∧ l.start = i.1 ∧
    l.b = i.2.val.1 ∧ d.b = i.2.val.2 ∧ (s = l ∨ s = d)

private lemma actual_marker (X : Network V C D) (h : b ∈ markerSites X) :
    Marker X.val.1 b (markerRoles X b) := by
  have hb := (mem_filter.mp h).2
  rw [markerRoles,dite_eq_left hb]
  exact hb.choose_spec

private lemma opposite_pair (q : Move V C D → ℝ) (hq : ∀ e, 0 < q e) (hh : 2 ≤ H)
    (X : Network V C D) (hit : (b,c) ∈ markerPairs X R H r) :
    ∃ s t : Journey q hq, Opposite R s t ∧ s.start = X ∧ s.b = b ∧ t.b = c ∧
      s.L ≤ 2*r := by
  obtain ⟨hbc,_,lo,up,matchEnds⟩ := mem_filter.mp hit
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  obtain ⟨p,len⟩ := X.property.1.exists_walk_length_eq_dist b c
  have long : 2 ≤ p.length := len.symm ▸ hh.trans lo
  have rev : p.reverse.length = X.val.1.dist c b := by
    rw [p.length_reverse,len,SimpleGraph.dist_comm]
  obtain ⟨l,first,last⟩ := through_mouth X.property.1 p len long (actual_marker X hb)
  obtain ⟨d,first',last'⟩ := through_mouth X.property.1 p.reverse rev
    (by rwa [p.length_reverse]) (actual_marker X hc)
  rw [p.length_reverse] at d last'
  obtain ⟨Y,pl,cl,nl,yl,el,sl⟩ := rail_transport q hq X l
  obtain ⟨Z,pr,cr,nr,zr,er,sr⟩ := rail_transport q hq X d
  let s : Journey q hq :=
    ⟨X,Y,b,_,_,p.length,long,l,pl,cl,nl,yl,el,sl⟩
  let t : Journey q hq :=
    ⟨X,Z,c,_,_,p.length,long,d,pr,cr,nr,zr,er,sr⟩
  refine ⟨s,t,⟨rfl,rfl,last,last',len.symm,?_,?_⟩,rfl,rfl,rfl,len.le.trans up⟩
  · intro i lo hi
    change i < p.length at hi
    change railAt p.reverse (markerRoles X c) (p.length-i) = railAt p (markerRoles X b) i
    rw [railAt,ite_eq_right (by omega),railAt,ite_eq_right lo.ne',p.getVert_reverse,Nat.sub_sub_self hi.le]
  · dsimp only [s,t]
    rw [first,first']
    exact matchEnds

private def sortedEnds (a b : V) : V × V :=
  if Fintype.equivFin V a < Fintype.equivFin V b then (a,b) else (b,a)

private lemma recover_pair {i : PairIndex V C D R H r} {s : Journey q hq}
    (hit : RepresentsPair i s) :
    sortedEnds s.b (s.w s.L) = i.2.val := by
  obtain ⟨l,d,op,_,lb,db,t⟩ := hit
  have lt := (mem_filter.mp i.2.property).2.1
  rcases t with rfl | rfl
  · rw [op.dest,lb,db,sortedEnds,ite_eq_left lt]
  · rw [op.origin,db,lb,sortedEnds,ite_eq_right (not_lt_of_ge lt.le)]

private lemma same_index {i k : PairIndex V C D R H r}
    (start : i.1 = k.1) (ends : i.2.val = k.2.val) : i = k := by
  rcases i with ⟨X,e⟩
  rcases k with ⟨Y,f⟩
  change X = Y at start
  subst Y
  have eq : e = f := Subtype.ext ends
  rw [eq]

variable [Fintype C] {u U : ℝ}

/-- F3. One favourable journey for each counted pair, including the
    actual opposite-journey witnesses and both F2 multiplicity bounds.
    The routes need not be sampled by the stochastic law. -/
theorem marker_routes (hu : 0 < u) (huU : u ≤ U)
    (hr : ∀ e, u ≤ q e ∧ q e ≤ U) (loc : ExchangeLocal R q)
    (hh : 2 ≤ H) (r : ℕ) :
    ∃ s : PairIndex V C D R H r → Journey q hq,
      (∀ i, RepresentsPair i (s i) ∧ (s i).start = i.1 ∧ (s i).L ≤ 2*r ∧
        (u/U)^(2*(5*R+20)) ≤ odds (graphChannels q hq) (s i).path) ∧
      (∀ Y, (univ.filter fun i => (s i).finish = Y).card ≤ Fintype.card V * 6) ∧
      (∀ e, ∑ i, (s i).path.count e ≤ 24 * ((D+1)^(2*r) * (2*r))) := by
  have select (i : PairIndex V C D R H r) :
      ∃ v : Journey q hq, RepresentsPair i v ∧ v.start = i.1 ∧ v.L ≤ 2*r ∧
        (u/U)^(2*(5*R+20)) ≤ odds (graphChannels q hq) v.path := by
    obtain ⟨l,d,op,start,left,right,bound⟩ :=
      opposite_pair q hq hh i.1 (R := R) (r := r)
        (b := i.2.val.1) (c := i.2.val.2) i.2.property
    rcases (route_odds hu huU hr loc l d op).2 with good | good
    · exact ⟨l,⟨l,d,op,start,left,right,.inl rfl⟩,start,bound,good⟩
    · exact ⟨d,⟨l,d,op,start,left,right,.inr rfl⟩,op.input.trans start,
        op.length.le.trans bound,good⟩
  choose s hs using select
  refine ⟨s,hs,rail_multiplicities univ s (2*r) (fun i _ => (hs i).2.2.1) ?_⟩
  intro i _ k _ inputs a b
  apply same_index ((hs i).2.1.symm.trans (inputs.trans (hs k).2.1))
  rw [← recover_pair (hs i).1,← recover_pair (hs k).1,a,b]

end
end PhysicsLab.Repair
