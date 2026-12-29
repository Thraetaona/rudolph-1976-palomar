module

public import Frontier.RudolphPhase.Statements
public import Frontier.RudolphHeightBoundary.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPhase
open Frontier.RudolphMeridianLog Frontier.RudolphHeightBoundary Frontier.RudolphHeight
  Frontier.RudolphSingular Frontier.RudolphSpace Set
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {x : X} {A : Set X} {φ : C(↥A,Circle)}
  {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {deg : Travel x →+ ℤ}

theorem cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp only [cis,ContinuousMap.coe_mk,add_mul,Circle.exp_add]

theorem cis_sub (s t : ℝ) : cis (s-t) = cis s / cis t := by
  simp only [cis,ContinuousMap.coe_mk,sub_mul,Circle.exp_sub]

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_int (n : ℤ) : cis n = 1 := Circle.exp_int_mul_two_pi n

theorem integer {v} : cis v = 1 ↔ ∃ n : ℤ, v = n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp h
    exact ⟨n,mul_right_cancel₀ (by positivity : (2:ℝ) * Real.pi ≠ 0) hn⟩
  · rintro ⟨n,rfl⟩
    exact cis_int n

theorem descend (r : Regular deg Z) (hh : Good Z (AddMonoidHom.id ℤ) h) :
    ∃ f : C(X,Circle), ∀ y, f (Z.proj y) = cis (h y) := by
  choose s hs using r.onto
  let f := fun z => cis (h (s z))
  have eq (y) : f (Z.proj y) = cis (h y) := by
    obtain ⟨n,hn,_⟩ := r.principal y (s (Z.proj y)) (hs _).symm
    unfold f
    rw [← hn,hh.2.1 n,AddMonoidHom.id_apply,cis_sub,cis_int,div_one]
  have hc : Continuous f := (r.cover.isQuotientMap r.onto).continuous_iff.mpr (by
    rw [show f ∘ Z.proj = cis ∘ h from funext eq]
    exact cis.continuous.comp hh.1)
  exact ⟨⟨f,hc⟩,eq⟩

theorem prescribes (hh : Both Z (AddMonoidHom.id ℤ) h) : Prescribed Z A (-h) := by
  refine ⟨hh.2.1.continuousOn,?_⟩
  intro n y _
  simp only [Pi.neg_apply,hh.1.2.1 n,AddMonoidHom.id_apply]
  ring

theorem clock : Clock_Stmt := by
  intro X _ _ _ x A hA t ht test φ hφ deg Z reg one
  obtain ⟨b,hb⟩ := RudolphHeight.cyclic Z reg
  obtain ⟨f,hf⟩ := descend reg hb
  let R : C(↥A,Circle) := ⟨fun y => φ y / f y.val,by fun_prop⟩
  obtain ⟨q,hq⟩ := reg.monodromy t 0
  let v : C(I,ℝ) := ⟨fun u => (-(u:ℝ) - b (q u)) * (2 * Real.pi),
    (((continuous_subtype_val.neg).sub (hb.1.comp q.continuous)).mul continuous_const)⟩
  have ev (u) : Circle.exp (v u) = R ⟨t u,ht u⟩ := by
    change cis (-(u:ℝ) - b (q u)) = φ ⟨_,ht u⟩ / f (t u)
    rw [cis_sub,hφ,← hq,hf]
  have ends : q 1 = deck Z 1 (q 0) := by
    rw [q.target,q.source,transport,one,zero_add]
    exact congrArg (fun i : ℤ => (⟨x,i⟩ : Z.TotalSpace)) (add_zero 1).symm
  have closed : v 1 = v 0 := by
    simp only [v,ContinuousMap.coe_mk,ends,hb.2.1 1,AddMonoidHom.id_apply,
      Int.cast_one,show ((1:I):ℝ) = 1 from rfl,show ((0:I):ℝ) = 0 from rfl]
    ring
  obtain ⟨g,hg⟩ := (test R v ev).mp closed
  obtain ⟨w,hw⟩ := g.exists_restrict_eq hA
  let u (y) := b y + w (Z.proj y) / (2 * Real.pi)
  have hu (y) (hy : Z.proj y ∈ A) : cis (u y) = φ ⟨Z.proj y,hy⟩ := by
    have eq : cis (w (Z.proj y) / (2 * Real.pi)) = R ⟨_,hy⟩ := by
      change Circle.exp (w _ / _ * _) = _
      rw [div_mul_cancel₀ _ (by positivity : (2:ℝ) * Real.pi ≠ 0),
        show w (Z.proj y) = g ⟨_,hy⟩ from DFunLike.congr_fun hw ⟨_,hy⟩,hg]
    unfold u
    rw [cis_add,eq,← hf]
    exact mul_div_cancel _ _
  let z : Z.TotalSpace := ⟨x,(0:ℤ)⟩
  have hx : x ∈ A := t.source ▸ ht 0
  have unit : cis (u z) = 1 := by
    rw [hu z hx]
    rw [show (⟨Z.proj z,hx⟩ : ↥A) = ⟨t 0,ht 0⟩ from Subtype.ext t.source.symm]
    simpa only [show ((0:I):ℝ) = 0 from rfl,neg_zero,cis_zero] using hφ 0
  let v' := fun y => u y - u z
  have req : Prescribed Z A (-v') := by
    have hc : Continuous u := hb.1.add
      ((w.continuous.comp reg.cover.continuous).div_const _)
    refine ⟨(hc.sub continuous_const).neg.continuousOn,?_⟩
    intro n y _
    change -(b (deck Z n y) + w (Z.proj y) / _ - u z) = -(b y + w (Z.proj y) / _ - u z) + _
    rw [hb.2.1 n,AddMonoidHom.id_apply]
    ring
  obtain ⟨h,hh,eq⟩ := RudolphHeightBoundary.extend Z reg A hA _ req
  have match₁ (y) (hy : Z.proj y ∈ A) : h y = u y - u z := neg_injective (eq hy)
  refine ⟨h,hh,prescribes hh,(match₁ z hx).trans (sub_self _),?_⟩
  intro y hy
  rw [match₁ _ hy,cis_sub,unit,div_one,hu y hy]

theorem compact {Y : Type} [TopologicalSpace Y] {p : Y → X} {h : Y → ℝ}
    (hh : Strips p h) (ha : IsCompact A) : IsCompact (level p A h) := by
  simpa only [level,Icc_self] using hh A ha 0 0

theorem project : Page_Stmt := by
  intro X _ _ x A ha φ deg Z reg h hh read
  have c := compact hh.1.2.2.1 ha
  let _ := isCompact_iff_compactSpace.mp c
  have cut (y : ↥(level Z.proj A h)) : h y.val = 0 := y.property.2
  let p : ↥(level Z.proj A h) → ↥(page φ) := fun y =>
    ⟨⟨_,y.property.1⟩,(read.2 _ y.property.1).symm.trans (by rw [cut,cis_zero])⟩
  have inj : Function.Injective p := by
    intro y z e
    have same : Z.proj y.val = Z.proj z.val := congrArg (fun a : ↥(page φ) => a.val.val) e
    obtain ⟨n,hn,_⟩ := reg.principal _ _ same
    have v := hh.1.2.1 n y.val
    rw [hn,cut,cut,AddMonoidHom.id_apply,zero_sub,eq_comm,neg_eq_zero] at v
    have e0 : n = 0 := by exact_mod_cast v
    rw [e0] at hn
    apply Subtype.ext
    rw [← hn]
    exact congrArg (fun u : ℤ => (⟨Z.proj y.val,u⟩ : Z.TotalSpace))
      ((show ∀ i : ℤ, 0 + i = i from fun i => zero_add i) y.val.snd).symm
  have sur : Function.Surjective p := by
    intro y
    obtain ⟨z,ez⟩ := reg.onto y.val.val
    have hz : Z.proj z ∈ A := ez.symm ▸ y.val.property
    obtain ⟨n,hn⟩ := integer.mp ((read.2 z hz).trans
      ((congrArg φ (show (⟨Z.proj z,hz⟩ : ↥A) = y.val from Subtype.ext ez)).trans y.property))
    have h0 : h (deck Z n z) = 0 := by rw [hh.1.2.1 n,AddMonoidHom.id_apply,hn,sub_self]
    exact ⟨⟨deck Z n z,hz,h0⟩,Subtype.ext (Subtype.ext ez)⟩
  have hp : Continuous (Equiv.ofBijective p ⟨inj,sur⟩) :=
    ((reg.cover.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  exact ⟨c,hp.homeoOfEquivCompactToT2,fun _ => rfl⟩

end
end Frontier.RudolphPhase
