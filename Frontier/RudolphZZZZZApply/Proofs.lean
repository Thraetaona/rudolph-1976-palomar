module

public import Frontier.RudolphZZZZZApply.Statements
public import Frontier.RudolphZZZZCharacters.Proofs
public import Frontier.RudolphGen.Proofs
public import Frontier.RudolphZZShift.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphApply
open Frontier.RudolphSingular Frontier.RudolphTransport
noncomputable section

theorem finite : Finite_Stmt := by
  intro P W _ _ _ _ deg t h
  obtain ⟨n,a,A⟩ := RudolphGen.separate deg t h
  have base (x : deg.ker) : orbit deg t 0 x = x := by
    apply Subtype.ext
    change (0:ℤ) • t + x.val - (0:ℤ) • t = x.val
    rw [zero_zsmul,zero_add,sub_zero]
  have add (i j : ℤ) (x : deg.ker) :
      orbit deg t i (orbit deg t j x) = orbit deg t (i+j) x := by
    apply Subtype.ext
    change i • t + (j • t + x.val - j • t) - i • t = (i+j) • t + x.val - (i+j) • t
    rw [add_zsmul]
    simp only [sub_eq_add_neg,neg_add_rev,add_assoc]
  have inv (f : deg.ker →+ W) (hf : ∀ x, f (orbit deg t 1 x) = f x) :
      ∀ x, f x = 0 := by
    apply RudolphGen.invariant deg t h f
    intro x
    change ∀ x, f (rotate deg ((1:ℤ) • t) x) = f x at hf
    rw [one_zsmul] at hf
    exact hf x
  exact (RudolphShift.finite (orbit deg t) a base add (fun f hf => A f hf) inv).1

theorem cover : Cover_Stmt :=
  fun xs k d hs hd x hx _fg t ht h =>
  Exists.elim (RudolphCharacters.actual xs k d hs hd x hx t ht h) fun deg a =>
  Exists.elim a fun Z b =>
  Exists.elim b fun m H =>
  ⟨deg,Z,m,H.1,H.2.1,fun p S _pr =>
    letI : Finite (deg.ker →+ ZMod p) := finite deg (cls t) m
    H.2.2 p S⟩

end
end Frontier.RudolphApply
