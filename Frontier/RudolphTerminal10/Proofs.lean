module

public import Frontier.RudolphTerminal10.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter Topology
open scoped NNReal OnePoint
open Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8
  Frontier.RudolphCaps5Glue Frontier.RudolphLabels9
open Frontier.RudolphPlaced9 (Globe)
namespace Frontier.RudolphTerminal10
open Frontier.RudolphAction9 (Acts)
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphTowers Frontier.RudolphZRoots Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookGlue Frontier.RudolphBookLoops
  Frontier.RudolphSmooth Frontier.RudolphSmoothSigned Frontier.RudolphSignedBook
  Frontier.RudolphCaps5Actual Frontier.RudolphDown9
open Frontier.RudolphConnector9 (Domain)

theorem unit_turn {t : ℝ} (ht : 0 < t) (lt : t < 1) (s : Bool) :
    cis (oriented s t) ≠ 1 := by
  intro eq
  obtain ⟨k,h⟩ := integer.mp eq
  have hk : -1 < (k:ℝ) ∧ (k:ℝ) < 1 ∧ (k:ℝ) ≠ 0 := by
    rw [← h]
    cases s <;> simp only [oriented, ite_true, ite_false, Bool.false_eq_true] <;>
      exact ⟨by linarith,by linarith,by linarith⟩
  have a : -1 < k := by exact_mod_cast hk.1
  have b : k < 1 := by exact_mod_cast hk.2.1
  have e : k = 0 := by omega
  apply hk.2.2
  rw [e,Int.cast_zero]

theorem fixed : Fixed_Stmt := by
  intro X _ A D Z h x N S L i w num V j z r fix
  have st := V.step 1 j z r
  rw [Nat.cast_one,fix] at st
  have pair := Prod.mk.inj (V.injective st)
  have pos := num.level i
  have n : L.copies i = 1 := by
    have ret := V.family.slots.turn 1 j
    rw [← pair.1,Nat.cast_one] at ret
    have ph : cis (1/(L.copies i:ℝ)) = 1 := mul_right_cancel (ret.symm.trans (one_mul _).symm)
    by_contra ne
    have two : 1 < L.copies i := by omega
    have two' : 1 < (L.copies i:ℝ) := by exact_mod_cast two
    exact unit_turn (by positivity : 0 < 1/(L.copies i:ℝ)) (by rw [div_lt_iff₀ (by positivity : (0:ℝ) < L.copies i),one_mul]; exact two') true ph
  have root : L.root i = i :=
    num.unique _ _ (num.top i).2 ((num.top i).1.trans n.symm)
  have inc : L.incoming i = (0,1) := by
    rcases num.step i with ⟨_,a⟩|⟨k,_,eq,_⟩
    · exact a
    have b : 2 ≤ L.copies k * L.p k :=
      (num.size k).1.trans (Nat.le_mul_of_pos_left _ (num.level k))
    omega
  have start := V.atStart
  rw [(endpoints _ _ _ _ RudolphBookCyclic.inner).1 rfl,inc] at start
  have vzero : V.b = 0 := by
    cases sign : L.positive (L.root i) <;>
      simpa [sign,oriented,RudolphBookNodes.turns] using start
  have a := (Prod.mk.inj pair.2).1
  rw [n,Nat.cast_one,div_one,one_mul,vzero,rate,mul_zero,zero_add] at a
  refine ⟨root,?_⟩
  by_contra ne
  have lo : 1/4 < r.val := lt_of_le_of_ne r.property.1 (fun e => ne (Subtype.ext e.symm))
  have hi := r.property.2
  have p : 2 ≤ (L.p i:ℝ) := by exact_mod_cast (num.size i).1
  have q : (L.p i:ℝ) < L.q i := by exact_mod_cast (num.size i).2
  have bound : 1 < (L.p i:ℝ) * L.q i := by nlinarith
  have lt : (4*r.val-1)*(1/((L.p i:ℝ)*L.q i)) < 1 := by
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by linarith : 0 < (L.p i:ℝ)*L.q i),one_mul]
    linarith
  have gt : 0 < (4*r.val-1)*(1/((L.p i:ℝ)*L.q i)) :=
    mul_pos (by linarith) (div_pos one_pos (by linarith))
  exact unit_turn gt lt _ (mul_right_cancel (a.symm.trans (one_mul _).symm))

theorem closed : Closed_Stmt := by
  intro P Y _ _ _ d e a ρ j b tube ha lt cb
  let _ : CompactSpace ↥disk2 := RudolphCaps5Glue.compact
  let left (x : P) := j (x,1)
  let right (z : ↥disk2) := e (z.val,(a:ℂ))
  have cl : Continuous left := by unfold left; fun_prop
  have cr : Continuous right := by
    refine e.continuousOn.comp_continuous (show Continuous (fun z : ↥disk2 => (z.val,(a:ℂ))) by fun_prop) ?_
    intro z
    apply tube.band
    exact ⟨z.property,by rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,
      Real.norm_of_nonneg ha.le]; exact lt.le⟩
  have eq : Domain j e a b = b ⁻¹' (range left ∪ range right) := by
    ext x
    simp only [Domain,mem_ofPred_eq,mem_preimage,mem_union,mem_range,left,right,eq_comm]
  rw [eq]
  exact ((isCompact_range cl).isClosed.union (isCompact_range cr).isClosed).preimage cb

theorem actual : Actual_Stmt := by
  intro X _ A D Z h x _ w n m K idx pos G V S l δ u time hm cl compactV globe roots fixedS ori act
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have inc : S ⊆ trim V := by
    rintro _ hy ⟨i,c,z,r,ne,_,rfl⟩
    exact ne (fixed num (V i) c z r (fixedS 1 _ hy)).2
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp (compactV.of_isClosed_subset cl inc)
  let t (j : Fin m) : Slot G.D :=
    ⟨(G.label.root j).val,⟨0,num.level _⟩,true⟩
  have inj : Function.Injective t := by
    intro i j e
    exact G.label.root.injective (Subtype.ext (congrArg Sigma.fst e))
  have eq (j z) : (δ (t j) z).val = l j z := by
    rw [ori]
    exact congrArg (fun a : C(Circle,Slice Z A h) => a z) (roots j (t j).2.1)
  have rangeT (b : Slot G.D) :
      b ∈ range t ↔ G.D.root b.1 = b.1 ∧ b.2.2 = true := by
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨(G.label.root j).property,rfl⟩
    rcases b with ⟨i,c,d⟩
    change G.D.root i = i ∧ d = true → _
    rintro ⟨ri,rfl⟩
    obtain ⟨j,hj⟩ := G.label.root.surjective ⟨i,ri⟩
    have eqj : (G.label.root j).val = i := congrArg Subtype.val hj
    subst i
    have lev := (num.top (G.label.root j).val).1
    rw [(G.label.root j).property] at lev
    have ec : c = (t j).2.1 := by
      apply Fin.ext
      change c.val = 0
      have hlt := c.isLt
      omega
    exact ⟨j,by rw [ec]⟩
  obtain ⟨γ,e,F,he,ie,eb,ed,eu,cover,germs⟩ :=
    RudolphJoin10.terminal hm globe inc inj eq act (fixedS time)
  refine ⟨inc,inferInstance,t,γ,e,F,inj,fun _ => ⟨rfl,rfl⟩,rangeT,?_,he,ie,eb,ed,eu,cover,germs⟩
  intro b z
  constructor
  · intro mem
    have fix := fixedS 1 _ mem
    rw [ori] at fix
    obtain ⟨hi,side⟩ := fixed num (V b.1) b.2.1 (longitude b.2.2 z) (RudolphRings.rim b.2.2) fix
    refine (rangeT b).mpr ⟨hi,?_⟩
    by_contra bad
    simp [RudolphRings.rim,bad] at side
    have hh := congrArg Subtype.val side
    norm_num [RudolphBookCyclic.inner,outerRim] at hh
  rintro ⟨j,rfl⟩
  rw [eq,← he]
  exact (γ j z).property

end Frontier.RudolphTerminal10
end
