module

public import Frontier.RudolphRimAction.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRimAction
open Frontier.RudolphZSurface
open Frontier.RudolphHelix Frontier.RudolphHandleCharacters Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval
noncomputable section

theorem multiples {p : ℕ} [Fact p.Prime] {C : Type} [AddCommGroup C]
    [Module (ZMod p) C] {z w : C} (a : w = z ∨ w = -z) :
    ∀ n : ℕ, ∃ m : ℕ, n • z = m • w := by
  intro n
  rcases a with rfl|rfl
  · exact ⟨n,rfl⟩
  refine ⟨(-(n:ZMod p)).val,?_⟩
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val,neg_smul,smul_neg,neg_neg]

set_option maxHeartbeats 1800000 in
theorem actual : Ring_Stmt := by
  intro p s r prime X E C _ _ _ _ _ _ x Z deg t T U α B H _ _ M N one up tp kill gt nz reg
    A h k F D R i tors above moves n L j S num div V y base u c a z w ne proj comm sign
    m shift side f d G Q
  have nw : w ≠ 0 := by rcases sign with h|h <;> simp [h,ne]
  obtain ⟨emb,step,⟨P⟩,power⟩ := RudolphRadial.circles H reg i tors.cover above V base u c a w
    nw proj comm (rim side)
  have member : f 1 ∈ ring V c side := Set.mem_range_self _
  obtain ⟨b,hb⟩ := tors.onto (f 1)
  let l : Fiber i f := ⟨b,hb⟩
  have law := RudolphRings.rims (r := r) (s := s) H one up tp kill D R i tors above moves num div V c side z
  obtain ⟨q,e,next,inside,_,deckeq,run,_,O,coords⟩ := (law _ member l).2
  let key : Fiber i f → E × Q := fun b => chart H z (e.symm b)
  have onto : Function.Surjective key := (charted H z ne).1.comp e.symm.surjective
  have coord (v : Fiber i f) : v.val.val = deck H.W (e.symm v).val l.val.val := by
    simpa using deckeq (e.symm v)
  have coordStep (v : Fiber i f) (n : ℕ) :
      (e.symm (step^[n] v)).val = (e.symm v).val + n • central H w := by
    have E := (coord (step^[n] v)).symm.trans (power v n)
    rw [coord v] at E
    have z' := congrArg (fun t : H.W.TotalSpace => (t.snd : H.group)) E
    let a0 : H.group := l.val.val.snd
    change (e.symm (step^[n] v)).val + a0 =
      n • central H w + ((e.symm v).val + a0) at z'
    rw [← add_assoc,((comm (e.symm v).val).nsmul_right n).eq.symm] at z'
    exact add_right_cancel z'
  have partEq (v v' : Fiber i f) : key v = key v' ↔
      JoinedIn (i ⁻¹' Set.range f) v.val v'.val := by
    rw [P.orbit,eq_comm]
    change chart H z _ = chart H z _ ↔ _
    rw [(charted H z ne).2.1]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨m,hm⟩ := multiples (p := p) sign b
      refine ⟨m,e.symm.injective (Subtype.ext ?_)⟩
      rw [coordStep,hb,← map_nsmul,← map_nsmul,hm]
    rintro ⟨b,rfl⟩
    obtain ⟨m,hm⟩ := multiples (p := p) (z := w) (w := z) (by rcases sign with h|h <;> simp [h]) b
    exact ⟨m,by rw [coordStep,← map_nsmul,← map_nsmul,hm]⟩
  have acts (b c : Fiber i f) : centers (T^(N*d)).toLinearMap O.a O.f (key b) = key c ↔
      JoinedIn (i ⁻¹' Set.range f) (R.act G b.val) c.val := by
    obtain ⟨v,hv⟩ := run b
    have j : JoinedIn (i ⁻¹' Set.range f) (R.act G b.val) (next b).val :=
      ⟨v,fun t => show i (v t) ∈ Set.range f from (hv t).symm ▸ inside t⟩
    have h : centers (T^(N*d)).toLinearMap O.a O.f (key b) = key (next b) := coords b
    rw [h,partEq]
    exact ⟨j.trans,j.symm.trans⟩
  have free (v) (hv : v ∈ i ⁻¹' Set.range f) : R.act G v ≠ v :=
    ((law (i v) hv ⟨v,rfl⟩).1 ne gt nz).2.2.2
  have grade : H.l G = ↑(N*d) := by
    have hg : H.l (central H z) = 0 := (H.e.symm (0,z)).property
    unfold G RudolphOnSheets.motion
    rw [map_add,map_nsmul,map_nsmul,hg,smul_zero,zero_add,H.over,one,nsmul_eq_mul,mul_one]
  have over (v z) (hv : i v = f z) :
      i (R.act G v) = f (cis ((p:ℝ)^(2*(r+1)+1)*turns (speed L j side))*z) := by
    rw [moves,hv,grade,(rotation num div V c side z).1 N]
    simp only [N,Nat.cast_pow,f]
  let g : C(Slice H.W A k,Slice H.W A k) := ⟨_,(R.act G).continuous⟩
  have angles (x : CentersOf O) :
      ∃ θ, Lift p s (r+1) ((m:ℝ)/p) (turns (speed L j side)) θ ∧
        ∃ b, key b = x.val ∧ ∀ t, R.act G (P.walk b t) = P.walk b (t+p*θ) := by
    obtain ⟨b,hb⟩ := onto x.val
    have jn : JoinedIn (i ⁻¹' Set.range f) b.val (R.act G b.val) :=
      ((acts b b).mp (by rw [hb]; exact x.property)).symm
    have endpt : g^[s] b.val = (step^[s*m] b).val := by
      apply Subtype.ext
      have eq := ((law _ member b).1 ne gt nz).2.1
      rw [power, mul_smul,← map_nsmul (central H),← shift,map_nsmul]
      exact eq
    obtain ⟨θ,hθ,eq⟩ := angle tors.cover emb.injective prime.out.pos P g s (r+1) m _ over b jn endpt
    exact ⟨θ,hθ,b,hb,eq⟩
  choose θ hθ real using angles
  exact ⟨O,θ,⟨step,P,key,onto,partEq,acts,free,real⟩,hθ⟩

end
end Frontier.RudolphRimAction
