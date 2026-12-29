module

public import Frontier.RudolphRings.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {j : Fin n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

theorem divides {S : ℕ} (num : Numeric L S) (j : Fin n) (side : Bool) :
    0 < (speed L j side).2 ∧ L.copies j * (speed L j side).2 ∣ S := by
  cases side with
  | false =>
    exact ⟨Nat.mul_pos (by have := (num.size j).1; omega)
      (by have := num.size j; omega),num.divides j⟩
  | true =>
    change 0 < (L.incoming j).2 ∧ L.copies j * (L.incoming j).2 ∣ S
    rcases num.step j with ⟨root,eq⟩|⟨i,_,count,_,eq,_⟩
    · rw [eq,root,(num.top _).1]
      simp
    · rw [eq,count,mul_assoc]
      exact ⟨by have := num.size i; dsimp; omega,num.divides i⟩

theorem rotation : Rotation_Stmt := by
  intro X _ A F Z h x n L j D S s num div C c side v a
  have first (m : ℕ) : D.act (m*L.copies j : ℕ) (a v) =
      a (cis ((m:ℝ)*turns (speed L j side))*v) := by
    have e : C.family.slots.step^[m*L.copies j] c = c := by
      rw [mul_comm,Function.iterate_mul]
      exact Function.iterate_fixed (C.family.slots.cycle c) m
    have hn : (L.copies j:ℝ) ≠ 0 := by exact_mod_cast (num.level j).ne'
    change D.act _ (C.circles (c,v,rim side)) = C.circles (c,_,rim side)
    rw [C.step,e,Nat.cast_mul,mul_div_cancel_right₀ _ hn]
    cases side
    · rw [show rim false = outerRim from rfl,C.atEnd]
      rfl
    · rw [show rim true = RudolphBookCyclic.inner from rfl,C.atStart]
      rfl
  refine ⟨first,fun k => ?_⟩
  obtain ⟨pos,dvd⟩ := divides num j side
  obtain ⟨b,hb⟩ := dvd.trans (div.trans (dvd_mul_right s k))
  let θ := speed L j side
  have eq : s*k = (θ.2*b)*L.copies j := by rw [hb,mul_assoc,mul_comm]
  have ha : (θ.2:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have et : (↑(θ.2*b) : ℝ)*turns (speed L j side) = ((b:ℤ)*θ.1 : ℤ) := by
    change (↑(θ.2*b) : ℝ)*((θ.1:ℝ)/θ.2) = _
    push_cast
    field_simp
  rw [eq,first,et,cis_int,one_mul]

theorem rims : Rims_Stmt := by
  intro p s r _ X E C _ _ _ _ _ x Z deg t T U α B H _ _ M N one up tp kill A h k F D R i
    tors above moves n L j S num div V c side z d w G Q A' y member Y b
  let g := (M*d) • H.π t
  have grade : H.l g = ↑(M*d) := by
    unfold g
    rw [map_nsmul,H.over,one,nsmul_eq_mul,mul_one]
  have stays : Set.MapsTo (D.act (H.l g)) A' A' := by
    rintro _ ⟨v,rfl⟩
    rw [grade]
    exact ⟨_,(rotation num div V c side v).1 M |>.symm⟩
  constructor
  · intro nz gt pos
    apply stride (s := s) (r := r) (d := d) H one up tp kill D R i tors moves z nz gt pos b.val
    have e : i b.val = y := b.property
    change D.act (s • H.l g) (i b.val) = _
    rw [e,grade,nsmul_eq_mul,←Nat.cast_mul]
    obtain ⟨v,hv⟩ := member
    rw [←hv]
    exact (rotation num div V c side v).2 (M*d)
  · have mem := member
    obtain ⟨v,hv⟩ := mem
    obtain ⟨u,hu⟩ := stays member
    let f := seam V (rim side) c
    let q := PathConnectedSpace.somePath u v
    let a : Path (D.act (H.l g) y) y := (q.map f.continuous).cast hu.symm hv.symm
    have inside : ∀ t, a t ∈ A' := fun t => ⟨q t,rfl⟩
    exact revolve (s := s) (r := r) (d := d) H one up tp kill D R i tors above moves z A' y member stays a inside b

end
end Frontier.RudolphRings
