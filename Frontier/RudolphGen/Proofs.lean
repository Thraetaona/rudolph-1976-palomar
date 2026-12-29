module

public import Frontier.RudolphGen.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphGen
open Frontier.RudolphLift Frontier.RudolphTransport
noncomputable section

variable {P : Type} [AddGroup P] {deg : P →+ ℤ} {t : P}

private def read (m : Meridian deg t) (z : ℤ) (g : P) : deg.ker :=
  rotate deg (z • t) (strip m g)

private lemma read_zero (m : Meridian deg t) (z : ℤ) : read m z 0 = 0 := by
  apply Subtype.ext
  change z • t + (0 - (deg 0) • t) - z • t = 0
  simp

private lemma read_at_zero (m : Meridian deg t) (g : P) : read m 0 g = strip m g := by
  apply Subtype.ext
  change (0 : ℤ) • t + (strip m g).val - (0 : ℤ) • t = (strip m g).val
  rw [zero_zsmul,zero_add,sub_zero]

private lemma strip_on_ker (m : Meridian deg t) (g : deg.ker) : strip m g.val = g := by
  apply Subtype.ext
  change g.val - deg g.val • t = g.val
  rw [show deg g.val = 0 from g.property,zero_zsmul,sub_zero]

private lemma read_add (m : Meridian deg t) (z : ℤ) (g h : P) :
    read m z (g+h) = read m z g + read m (z+deg g) h := by
  apply Subtype.ext
  change z • t + (g + h - (deg (g+h)) • t) - z • t =
    (z • t + (g - deg g • t) - z • t) +
      ((z+deg g) • t + (h - deg h • t) - (z+deg g) • t)
  rw [map_add,add_zsmul,add_zsmul]
  simp only [sub_eq_add_neg,neg_add_rev,add_assoc,neg_add_cancel_left]

theorem generate : Generate_Stmt := by
  intro P _ _ deg t m
  obtain ⟨S,gen,hfin⟩ := AddGroup.fg_iff.mp (inferInstance : AddGroup.FG P)
  let : Fintype S := hfin.fintype
  let e := Fintype.equivFin S
  let a : Fin (Fintype.card S) → deg.ker := fun i => strip m (e.symm i).val
  let H := AddSubgroup.closure (tests deg t a)
  have all (g : P) : ∀ z, read m z g ∈ H := by
    have hg : g ∈ AddSubgroup.closure S := by rw [gen]; trivial
    induction hg using AddSubgroup.closure_induction with
    | mem x hx =>
      intro z
      apply AddSubgroup.subset_closure
      refine ⟨e ⟨x,hx⟩, z, ?_⟩
      unfold a
      rw [e.symm_apply_apply]
      rfl
    | zero =>
      intro z
      rw [read_zero]
      exact H.zero_mem
    | add x y _ _ ix iy =>
      intro z
      rw [read_add]
      exact H.add_mem (ix _) (iy _)
    | neg x _ ix =>
      intro z
      have eq := read_add m (z - deg x) x (-x)
      rw [sub_add_cancel,add_neg_cancel,read_zero] at eq
      rw [← neg_eq_of_add_eq_zero_right eq.symm]
      exact H.neg_mem (ix _)
  refine ⟨_, a, top_le_iff.mp ?_⟩
  intro g _
  have h := all g.val 0
  rw [read_at_zero,strip_on_ker] at h
  exact h

theorem separate : Separate_Stmt := by
  intro P _ _ deg t m
  obtain ⟨n,a,gen⟩ := generate deg t m
  refine ⟨n,a,?_⟩
  intro W _ χ vanish g
  have le : AddSubgroup.closure (tests deg t a) ≤ χ.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,z,rfl⟩
    exact (AddMonoidHom.mem_ker).mpr (vanish i z)
  rw [gen] at le
  exact (AddMonoidHom.mem_ker).mp (le (show g ∈ (⊤ : AddSubgroup deg.ker) from trivial))

theorem invariant : Invariant_Stmt := by
  intro P _ deg t m W _ χ fixed
  have every (g : P) (z : ℤ) : χ (read m z g) = χ (strip m g) := by
    have succ (i : ℤ) : χ (read m (i+1) g) = χ (read m i g) := by
      rw [← fixed (read m i g)]
      apply congrArg χ
      apply Subtype.ext
      change (i+1) • t + _ - _ = t + (i • t + _ - _) - t
      rw [add_comm i 1, add_zsmul, one_zsmul]
      simp only [sub_eq_add_neg, neg_add_rev, add_assoc]
    induction z using Int.induction_on with
    | zero => rw [read_at_zero]
    | succ i ih => rw [succ,ih]
    | pred i ih => rw [← succ,sub_add_cancel,ih]
  let q : P →+ W := {
    toFun := fun g => χ (strip m g)
    map_zero' := by rw [← read_at_zero,read_zero,map_zero]
    map_add' := by
      intro x y
      have e := read_add m 0 x y
      rw [read_at_zero, read_at_zero, zero_add] at e
      rw [e,map_add,every] }
  have h : q t = 0 := by
    change χ (strip m t) = 0
    rw [show strip m t = 0 by
          apply Subtype.ext
          change t - deg t • t = 0
          rw [m.one,one_zsmul,sub_self],map_zero]
  intro g
  exact (congrArg χ (strip_on_ker m g)).symm.trans (m.determines q h g.val)

end
end Frontier.RudolphGen
