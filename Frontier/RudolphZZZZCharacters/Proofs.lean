module

public import Frontier.RudolphZZZZCharacters.Statements
public import Frontier.RudolphZZZWedge.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCharacters
open Frontier.RudolphTransport
noncomputable section

theorem universal : Universal_Stmt := by
  intro G _ p
  have onto : Function.Surjective (abelian G p) := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  refine ⟨onto,?_⟩
  intro E _ _ f sep
  have same (g h : G) (e : abelian G p g = abelian G p h) : f g = f h :=
    sep _ _ (fun χ => congrFun (congrArg Subtype.val e) (χ.comp f))
  obtain ⟨r,hr⟩ := onto.hasRightInverse
  have add (a b : values G p) : f (r (a+b)) = f (r a) + f (r b) :=
    (same _ _ ((hr _).trans (show a + b = abelian G p (r a + r b) by
      rw [map_add,hr a,hr b]))).trans (map_add f _ _)
  refine ⟨(AddMonoidHom.mk' (f ∘ r) add).toZModLinearMap p,fun g => same _ _ (hr _),?_⟩
  intro F hF
  ext1 a
  exact (congrArg F (hr a).symm).trans (hF _)

variable {P : Type} [AddGroup P] (deg : P →+ ℤ) (t : P) (p : ℕ)

private def rotation : deg.ker →+ deg.ker :=
  AddMonoidHom.mk' (rotate deg t) (by
    intro a b
    apply Subtype.ext
    change t+(a.val+b.val)-t = (t+a.val-t)+(t+b.val-t)
    simp only [sub_eq_add_neg,add_assoc,neg_add_cancel_left])

private theorem onto_rotation : Function.Surjective (rotation deg t) := by
  intro a
  refine ⟨rotate deg (-t) a,Subtype.ext ?_⟩
  change t+(-t+a.val- -t)-t = a.val
  simp only [sub_eq_add_neg,neg_neg,add_assoc,add_neg_cancel,add_zero,add_neg_cancel_left]

private theorem finite [Fact p.Prime] [Finite (deg.ker →+ ZMod p)] :
    Finite ↥(values deg.ker p) := by infer_instance

theorem period : Period_Stmt := by
  intro P _ deg t p S hp _ hS
  have : Finite ↥(values deg.ker p) := finite deg p
  obtain ⟨onto,univ⟩ := universal deg.ker p
  have sep (u v : values deg.ker p) (h : ∀ χ : values deg.ker p →+ ZMod p, χ u = χ v) : u = v := by
    apply Subtype.ext
    funext χ
    exact h (AddMonoidHom.mk' (fun a => a.val χ) (fun _ _ => rfl))
  obtain ⟨F,hF,_⟩ := univ _ ((abelian deg.ker p).comp (rotation deg t)) sep
  have sur : Function.Surjective F := by
    intro v
    obtain ⟨g,rfl⟩ := onto v
    obtain ⟨x,rfl⟩ := onto_rotation deg t g
    exact ⟨_,hF x⟩
  let T := LinearEquiv.ofBijective F ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  have : Finite (values deg.ker p ≃ₗ[ZMod p] values deg.ker p) :=
    Finite.of_injective (fun T : values deg.ker p ≃ₗ[ZMod p] values deg.ker p => ⇑T)
      DFunLike.coe_injective
  obtain ⟨r,u,nd,order⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos T).ne' p hp.out.ne_one
  refine ⟨T,r,S*u,fun g => (hF g).symm,dvd_mul_right S u,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_ne_zero hS (mt (ZMod.natCast_eq_zero_iff _ _).mp nd)
  · rw [← orderOf_dvd_iff_pow_eq_one,order]
    exact mul_dvd_mul (pow_dvd_pow p (by omega)) (dvd_mul_left u S)

theorem actual : Actual_Stmt :=
  fun xs k d hs hd x hx t ht h =>
  Exists.elim (RudolphWedge.lift xs k d hs hd x hx t ht h) fun deg a =>
  Exists.elim a fun Z b =>
  Exists.elim b fun m H =>
  ⟨deg,Z,m,H.1,H.2.1,fun p S _pr _ff h₂ hS =>
    letI : Finite ↥(values deg.ker p) := finite deg p
    Exists.elim (period deg (RudolphSingular.cls t) p S hS) fun T P =>
    Exists.elim P fun r Q =>
    Exists.elim Q fun s L =>
    ⟨T,r,s,L.1,L.2.1,L.2.2.1,L.2.2.2,
      H.2.2 (E := ↥(values deg.ker p)) p (2*r+1) s T (abelian deg.ker p) h₂ L.2.2.1 L.2.2.2
        (universal deg.ker p).1 L.1⟩⟩

end
end Frontier.RudolphCharacters
