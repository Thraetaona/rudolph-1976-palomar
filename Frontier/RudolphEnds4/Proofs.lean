module

public import Frontier.RudolphEnds4.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphEnds4
open Frontier.RudolphZSurface
open Frontier.RudolphHelix Frontier.RudolphHandleCharacters Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval
noncomputable section


open Frontier.RudolphRimAction Frontier.RudolphSeamLines Frontier.RudolphSeamCriteria

open Frontier.RudolphPlaces

theorem slot : Slot_Stmt := by
  intro n f x cycle reach k ret
  have per : Function.IsPeriodicPt f n x := cycle
  by_contra hd
  have pos : 0 < k%n := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  have p : Function.IsPeriodicPt f (k%n) x := (per.iterate_mod_apply k).trans ret
  let g : Fin (k%n) → Fin n := fun i => f^[i.val] x
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨j,rfl⟩ := reach y
    exact ⟨⟨_,Nat.mod_lt j pos⟩,p.iterate_mod_apply j⟩
  have h := Fintype.card_le_of_surjective g onto
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact (Nat.mod_lt k (Fin.pos x)).not_ge h

set_option maxHeartbeats 2300000 in
theorem ends : Ends_Stmt := by
  intro p s r prime X E C _ _ _ _ _ _ x Z deg t T U α B H _ _ M N one up tp kill gt nz reg
    A h F D R i above moves n L S num div cop V y base u a z hol K W _ _ _ block f L' cl l lo g Q
  have cov : IsCoveringMap i := by
    have eq : ⇑i = (level Z.proj A h).restrictPreimage (forget Z H.W H.l) :=
      funext fun b => Subtype.ext (above b)
    rw [eq]
    exact H.further.restrictPreimage _
  have tors := RudolphTogether.sheets H.reg
    (fun q => ⟨((H.sheets q).symm (0,0)).val,((H.sheets q).symm (0,0)).property⟩)
    D R i cov above moves
  refine ⟨?_,RudolphPlaces.all (s := s) (r := r) H one up tp kill gt nz reg D R i tors above
    moves num div cop V base u a z hol block f cl l lo⟩
  intro j c side
  let a' := seam (V j) (rim side) c
  let A' := i ⁻¹' ring (V j) c side
  let v := R.act g
  have grade : H.l g = ↑(N*L.copies l) := by
    have hg : H.l (central H (z l)) = 0 := (H.e.symm (0,z l)).property
    unfold g RudolphOnSheets.motion
    rw [map_add,map_nsmul,map_nsmul,hg,smul_zero,zero_add,H.over,one,nsmul_eq_mul,mul_one]
  have power (b) (hb : b ∈ A') :
      (v^[s] b).val = deck H.W (s • (((p-1)/2) • central H (z l))) b.val ∧ v b ≠ b := by
    have fixed : D.act (s • H.l ((M*L.copies l) • H.π t)) (i b) = i b := by
      rw [map_nsmul,H.over,one,nsmul_eq_mul,nsmul_eq_mul,mul_one,← Nat.cast_mul]
      obtain ⟨w,hw⟩ := hb
      rw [← hw]
      exact (rotation num div (V j) c side w).2 _
    have k := stride (r := r) (d := L.copies l) H one up tp kill D R i tors moves (z l)
      (cl.nonzero l) gt nz b fixed
    exact ⟨k.2.1,k.2.2.2⟩
  intro b hb
  refine ⟨(power b hb).2,?_⟩
  intro joined
  have vb : v b ∈ A' := by
    obtain ⟨q,hq⟩ := joined
    simpa [v,A'] using hq 1
  have ret : (V j).family.slots.step^[N*L.copies l] c = c := by
    obtain ⟨w,hw⟩ := hb
    obtain ⟨z,hz⟩ := vb
    change seam _ _ _ _ = i (R.act g b) at hz
    rw [moves,grade,← hw] at hz
    change (V j).circles (c,z,rim side) = D.act _ ((V j).circles (c,w,rim side)) at hz
    rw [(V j).step] at hz
    exact congrArg Prod.fst ((V j).injective hz.symm)
  have divides := slot _ c ((V j).family.slots.cycle c) ((V j).family.slots.reaches c) _ ret
  refine (criteria cl gt cop s (r+1) nz l lo j).1.mpr ⟨divides,?_⟩
  have stay : Set.MapsTo v A' A' := by
    intro d hd
    obtain ⟨w,hw⟩ := hd
    change i (R.act g d) ∈ Set.range a'
    rw [moves,grade,← hw]
    change D.act _ ((V j).circles (c,w,rim side)) ∈ Set.range a'
    rw [(V j).step,ret]
    exact ⟨_,rfl⟩
  have mv {q w} (p : JoinedIn A' q w) : JoinedIn A' (v q) (v w) :=
    (p.map v.continuous.continuousOn).mono stay.image_subset
  obtain ⟨_,step,⟨L₀⟩,eq⟩ := RudolphRadial.circles H reg i cov above (V j) base (u j) c (a j c)
    (z j) (cl.nonzero j) ((hol j).2 c) (hol j).1 (rim side)
  obtain ⟨b₀,hb₀⟩ := L₀.whole b hb
  have path : JoinedIn A' b₀.val b := (L₀.part _ _).mpr hb₀
  have fixed : JoinedIn A' b₀.val (v b₀.val) := (path.trans joined).trans (mv path).symm
  have mem : b₀.val ∈ A' := by
    change i b₀.val ∈ Set.range a'
    exact ⟨1,(show i b₀.val = a' 1 from b₀.property).symm⟩
  have iter (n : ℕ) : JoinedIn A' b₀.val (v^[n] b₀.val) := by
    induction n with
    | zero => exact JoinedIn.refl mem
    | succ n ih => rw [Function.iterate_succ_apply']; exact fixed.trans (mv ih)
  have im : i (v^[s] b₀.val) = a' 1 := by
    apply Subtype.ext
    rw [above,(power _ mem).1]
    have hh : H.l (central H (z l)) = 0 := (H.e.symm (0,z l)).property
    refine Eq.trans ?_ (congrArg Subtype.val (show i b₀.val = a' 1 from b₀.property))
    rw [above]
    let y0 : H.group := b₀.val.val.snd
    refine congrArg (fun n : ℤ => (⟨b₀.val.val.proj,n⟩ : Z.TotalSpace))
      (show H.l (s • (((p-1)/2) • central H (z l)) + y0) = H.l y0 from ?_)
    rw [map_add,map_nsmul,map_nsmul,hh,smul_zero,smul_zero,zero_add]
  let q : Fiber i a' := ⟨v^[s] b₀.val,im⟩
  obtain ⟨m,hm⟩ := (L₀.orbit b₀ q).mp (iter s)
  refine ⟨m,central_inj H ?_⟩
  have e := eq b₀ m
  rw [hm] at e
  change (v^[s] b₀.val).val = _ at e
  rw [(power _ mem).1] at e
  have a₀ := congrArg (fun t : H.W.TotalSpace => (t.snd : H.group)) e
  rw [map_nsmul,map_nsmul,mul_smul]
  exact add_right_cancel a₀

end
end Frontier.RudolphEnds4
