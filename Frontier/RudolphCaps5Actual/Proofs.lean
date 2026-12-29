module

public import Frontier.RudolphCaps5Actual.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Actual
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section


open Frontier.RudolphHelix Frontier.RudolphHandleCharacters Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval



open Frontier.RudolphRimAction Frontier.RudolphSeamLines Frontier.RudolphSeamCriteria

open Frontier.RudolphPlaces

open Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Mount Frontier.RudolphEnds4

variable {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

theorem region : Region_Stmt := by
  intro X _ A F Z h x n L D s S num div V
  refine ⟨⟨?_,?_,fun _ hx => hx⟩,fun cover per => ⟨cover,?_,per⟩⟩
  · rintro j c d _ ⟨z,rfl⟩
    simpa using (rotation num div (V j) c d z).2 1
  · intro y hy
    change D.act s y = y at hy
    change D.act s (D.act 1 y) = _
    rw [← D.mul,add_comm,D.mul,hy]
  intro y hy bad
  obtain ⟨j,c,z,r,l,u,eq⟩ := bad
  let f := (V j).family.slots.step
  let b := f^[L.copies j - 1] c
  let q := cis (((1:ℕ)/(L.copies j:ℝ)) *
    rate (L.p j) (L.q j) (V j).b (L.positive (L.root j)) r)
  have step : f^[1] b = c := by
    rw [Function.iterate_one]
    unfold b
    rw [← Function.iterate_succ_apply' f,Nat.succ_eq_add_one,Nat.sub_add_cancel (num.level j)]
    exact (V j).family.slots.cycle c
  refine hy ⟨j,b,q⁻¹*z,r,l,u,(D.act 1).injective ?_⟩
  have e := (V j).step 1 b (q⁻¹*z) r
  change D.act 1 _ = (V j).circles (f^[1] b,q*(q⁻¹*z),r) at e
  rw [step,mul_inv_cancel_left] at e
  exact e.trans eq

theorem fin {Y Z G : Type} [TopologicalSpace Y] [TopologicalSpace Z] [AddGroup G] [Finite G]
    {i : C(Y,Z)} {u : G → C(Y,Y)} (P : Principal i u) (a : C(Circle,Z)) : Finite (Fiber i a) := by
  obtain ⟨y,hy⟩ := P.onto (a 1)
  let lift (g : G) : Fiber i a := ⟨u g y,(P.above _ _).trans hy⟩
  apply Finite.of_surjective lift
  intro b
  obtain ⟨g,hg⟩ := P.orbit y b.val (hy.trans (show i b.val = a 1 from b.property).symm)
  exact ⟨g,Subtype.ext hg⟩

theorem sides : Function.Injective rim := by
  intro x y e
  have h := congrArg Subtype.val e
  cases x <;> cases y <;> norm_num [rim,RudolphBookCyclic.inner,outerRim] at *

theorem last {G : Type} [AddGroup G] [TopologicalSpace G]
    {W : FiberBundleCore X X G} {k : W.TotalSpace → ℝ} {l : G →+ ℤ} {u : G}
    (R : Return F.flow W k l u x) (a t : G) {s p : ℕ}
    (comm : AddCommute a t) (kill : p • a = 0) (b : Slice W A k) (fix : (R.act t)^[s] b = b) :
    (R.act (a+t))^[s*p] b = b := by
  rw [iterateAct,comm.add_nsmul,mul_smul,kill,smul_zero,zero_add,← iterateAct,
    Function.iterate_mul]
  exact Function.iterate_fixed fix _

set_option maxHeartbeats 3500000 in
theorem actual : Actual_Stmt := by
  intro p s r prime X E C _ _ _ _ _ _ x Z deg t T U α B H _ _ M N finite one up tp kill gt nz reg
    A h F D R i above move n L S num div cop V y base u a z hol K W _ _ _ block f L' cl l lo g Q
    P rims agree region hr
  let _ := finite
  have cov : IsCoveringMap i := by
    have eq : ⇑i = (level Z.proj A h).restrictPreimage (forget Z H.W H.l) :=
      funext fun b => Subtype.ext (above b)
    rw [eq]
    exact H.further.restrictPreimage _
  have tors := RudolphTogether.sheets H.reg
    (fun q => ⟨((H.sheets q).symm (0,0)).val,((H.sheets q).symm (0,0)).property⟩)
    D R i cov above move
  let d := L.copies l
  let j := central H (z l)
  have grade : H.l g = ↑(N*d) := by
    have hg : H.l (central H (z l)) = 0 := (H.e.symm (0,z l)).property
    unfold g RudolphOnSheets.motion
    rw [map_add,map_nsmul,map_nsmul,hg,smul_zero,zero_add,H.over,one,nsmul_eq_mul,mul_one]
  have stable : MapsTo (R.act g) (i ⁻¹' region) (i ⁻¹' region) := by
    intro b hb
    change i (R.act g b) ∈ region
    rw [move,grade]
    have e := hr.2.1.iterate (N*d) (show i b ∈ region from hb)
    rwa [iterateAct,nsmul_eq_mul,mul_one] at e
  have per (b) (hb : b ∈ i ⁻¹' region) :
      (R.act g)^[s] b ≠ b ∧ (R.act g)^[s*p] b = b := by
    have pb : D.act (s • H.l ((M*d) • H.π t)) (i b) = i b := by
      rw [map_nsmul,H.over,one,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm,
        ← nsmul_eq_mul,← iterateAct]
      exact Function.iterate_fixed (hr.2.2 _ hb) _
    have e := stride (r := r) (d := d) H one up tp kill D R i tors move (z l)
      (cl.nonzero l) gt nz b pb
    refine ⟨e.2.2.1,last (F := F) R (((p-1)/2) • j) ((N*d) • H.π t) ?_ ?_ b e.1⟩
    · unfold N
      rw [RudolphStride.raise,mul_smul]
      exact (((RudolphStride.shift H one up d (z l)).nsmul_left _).nsmul_right _).symm
    let w : H.l.ker := ((p-1)/2) • H.e.symm (0,z l)
    exact congrArg Subtype.val (kill w)
  refine ⟨per,?_⟩
  have av := (ends (r := r) (s := s) H one up tp kill gt nz reg D R i above move num div cop
    V base u a z hol block f cl l lo).1
  have lift (j c d) := RudolphRadial.circles H reg i cov above (V j) base (u j) c (a j c)
    (z j) (cl.nonzero j) ((hol j).2 c) (hol j).1 (rim d)
  have maps (j) (hj : j ∈ returning L' f l) (c side) :
      MapsTo (R.act g) (i ⁻¹' range (rims j c side)) (i ⁻¹' range (rims j c side)) := by
    rintro b ⟨w,hw⟩
    have eq : L.copies j = d := (cl.signs l lo j hj).1
    change i (R.act g b) ∈ range (rims j c side)
    rw [move,grade,← eq,← hw]
    exact ⟨_,((rotation num div (V j) c side w).1 N).symm⟩
  have inc (j c side) : i ⁻¹' range (rims j c side) ⊆ i ⁻¹' region :=
    preimage_mono (hr.1 j c side)
  have sep (j c d c' d' z w) (he : rims j c d z = rims j c' d' w) : c = c' ∧ d = d' := by
    have h0 := (V j).injective he
    exact ⟨congrArg Prod.fst h0,sides (congrArg (fun x => x.2.2) h0)⟩
  have laws (j c side) : ∃ c' q, ∀ b z, i b = rims j c side z →
      i (R.act g b) = rims j c' side (q*z) := by
    refine ⟨(V j).family.slots.step^[N*d] c,
      cis (((N*d:ℕ)/(L.copies j:ℝ)) * rate (L.p j) (L.q j) (V j).b
        (L.positive (L.root j)) (rim side)),?_⟩
    intro b w he
    rw [move,grade,he]
    exact (V j).step _ _ _ _
  have peaks (j c side) : ∃ step, Nonempty (Circles i (rims j c side) p step) := by
    obtain ⟨_,step,hc,_⟩ := lift j c side
    exact ⟨step,hc⟩
  obtain ⟨frame⟩ := RudolphCaps5Moves.moves (a := rims) (L := L') (m := s*p)
    prime.out.pos cov sep peaks laws (fun j c side b hb => (per b (inc j c side hb)).2)
  have pos : 0 < s := Nat.pos_of_ne_zero (fun h0 => nz (h0 ▸ Nat.cast_zero))
  exact mount (L := L') (P := P) (a := rims) pos cov (fun j c d => (lift j c d).1.injective)
    (fun _ _ _ => fin tors _) maps av agree frame (i ⁻¹' region) inc stable
    (fun b hb => ⟨(per b hb).2,fun he => (per b hb).1 (Function.iterate_fixed he s)⟩)

end
end Frontier.RudolphCaps5Actual
