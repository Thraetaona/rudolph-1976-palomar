module

public import Frontier.RudolphSphere10.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
  Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8 Frontier.RudolphLabels9
open scoped Classical OnePoint
open Frontier.RudolphWide9 Frontier.RudolphTiles8Rims Frontier.RudolphTiles8
  Frontier.RudolphPattern10A Frontier.RudolphSew10 Frontier.RudolphPorts10
  Frontier.RudolphConnector9
namespace Frontier.RudolphSphere10

theorem carry {X B : Type} [TopologicalSpace X] {γ : B → C(Circle,X)}
    {F : C(Space γ,R)} {f : C(Disc,R)} {b : B} {c : Mark}
    (G : Germ f c includeCore) (h : ∀ z, F (fill γ b z) = f z) :
    Germ F c (disk γ b) := by
  obtain ⟨z,n,a,ε,m,h₁,h₂,e⟩ := G
  refine ⟨by rw [← fillCore,h];exact z,n,a,ε,m,h₁,h₂,?_⟩
  intro x ne small
  rw [← fillCore,h,e x ne small]

theorem paint : Paint_Stmt := by
  intro r hr p q hp hq cop σ u
  obtain ⟨fi,⟨b₀⟩,cn,in₁,mn,cf,in₂,mf,apart,bd⟩ := boundaries hr hp hq cop σ u
  let _ := fi
  let S := sheet r p q u
  let _ := compactWide r p q u
  let γ : Option (Roots p u) → C(Circle,↥S)
    | none => ⟨fun z => ⟨_,mn z⟩,cn.subtype_mk _⟩
    | some b => ⟨fun z => ⟨_,mf b z⟩,(cf.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have joint : Function.Injective (fun a : Option (Roots p u) × Circle => γ a.1 a.2) := by
    rintro ⟨_|b,z⟩ ⟨_|c,w⟩ e
    · rw [in₁ (show near p q σ u z = near p q σ u w from congrArg Subtype.val e)]
    · exact (apart c.val z w (congrArg Subtype.val e)).elim
    · exact (apart b.val w z (congrArg Subtype.val e.symm)).elim
    have eq : (b.val,z) = (c.val,w) := in₂ (congrArg Subtype.val e)
    rw [show b = c from Subtype.ext (congrArg Prod.fst eq),show z = w from congrArg Prod.snd eq]
  have pr : 4 ≤ r^p := hr.trans (le_self_pow₀ (by linarith) hp.ne')
  have pr' : 0 < r^p := by linarith
  obtain ⟨v,ev,sv,ov,fv,cv⟩ := signedCover (by linarith : 0 ≤ r) hp hq u σ
  let _ : CompactSpace ↥(region r p) := isCompact_univ_iff.mp (by
    rw [← range_eq_univ.mpr sv]; exact isCompact_range v.continuous)
  let i : C(↥(region r p),R) := ⟨fun x => ↑x.val,OnePoint.continuous_coe.comp continuous_subtype_val⟩
  let h := i.comp v
  have lh : Local h := by
    apply mapped i (fun _ _ e => Subtype.ext (OnePoint.coe_injective e)) v ov fv
    intro x hx
    obtain ⟨e,m,e'⟩ := cv.isLocalHomeomorphOn x (fun a => hx.1 (congrArg OnePoint.some a))
    refine ⟨e.source,e.open_source,m,?_⟩
    rw [e']
    exact e.injOn
  have eh (x) : h x = ↑(view σ (proj p q x.val)) :=
    congrArg (fun z : ℂ => (↑z : R)) (ev x)
  let a := small σ u
  let c := big r p σ b₀.val
  have same (b : Roots p u) : big r p σ b.val = c := by
    unfold c big
    rw [← Circle.coe_pow,← Circle.coe_pow,b.property,b₀.property]
  obtain ⟨na,nc,_,_⟩ := values hr hp hq σ u b₀.val 1
  have az : a ≠ 0 := norm_pos_iff.mp (by unfold a;rw [na];norm_num)
  have cz : c ≠ 0 := norm_pos_iff.mp (by unfold c;rw [nc];exact inv_pos.mpr pr')
  have ca : ‖c‖⁻¹ = r^p := by unfold c;rw [nc,inv_inv]
  obtain ⟨la,_,ga,_,_,infA,ra,_,sa⟩ := ports (Nat.mul_pos hp hq) az
  obtain ⟨_,lc,_,gc,infC,_,_,rc,sc⟩ := ports hq cz
  let k : Option (Roots p u) → C(Disc,R) := fun b => b.elim (low a (p*q)) (fun _ => high c q)
  have dis (y : R) (hy : y ∈ range (low a (p*q))) (hy' : y ∈ range (high c q)) : False := by
    induction y using OnePoint.rec with
    | infty => exact infA hy
    | coe y =>
      have l := (ra y).mp hy
      have g := (rc y).mp hy'
      rw [ca] at g
      unfold a at l
      rw [na] at l
      have t := norm_sub_norm_le y 1
      rw [norm_one] at t
      linarith
  have data : Sews γ h k := by
    refine ⟨joint,lh,?_,?_,?_,?_,?_,?_⟩
    · rintro (_|b)
      · exact la
      exact lc
    · rintro (_|b) z
      · rw [eh]
        exact congrArg OnePoint.some (values hr hp hq σ u b₀.val z).2.2.1.symm
      rw [eh]
      change poleAt (c * (z:ℂ)^q) = ↑(view σ (proj p q (far r σ b.val z)))
      rw [pole.2.2.2 _ (mul_ne_zero cz (pow_ne_zero _ (Circle.coe_ne_zero _))),
        ← same b,← (values hr hp hq σ u b.val z).2.2.2,inv_inv]
    · rintro (_|b) z ⟨x,e⟩
      · have lt := (sa z (v x).val).1 e.symm
        exact (not_lt_of_ge (v x).property.2) (lt.trans_eq na)
      have lt := (sc z (v x).val).2 e.symm
      exact (not_lt_of_ge (v x).property.1) (ca.symm.trans_lt lt)
    · rintro (_|b) (_|b') y m m'
      · rfl
      · exact (dis y m m').elim
      · exact (dis y m' m).elim
      rfl
    · rintro (_|b) x m
      · have le := (ra (v x).val).mp m
        have e : ‖(v x).val-1‖ = 1/2 := le_antisymm (le.trans_eq na) (v x).property.2
        rw [ev] at e
        obtain ⟨z,ez⟩ := (bd x.val x.property).1.mp e
        exact ⟨none,z,Subtype.ext ez.symm,rfl⟩
      have le := (rc (v x).val).mp m
      rw [ca] at le
      have e := le_antisymm (v x).property.1 le
      rw [ev] at e
      obtain ⟨b',z,ez⟩ := (bd x.val x.property).2.mp e
      exact ⟨some b',z,Subtype.ext ez.symm,rfl⟩
    intro y
    induction y using OnePoint.rec with
    | infty => exact Or.inr ⟨some b₀,infC⟩
    | coe y =>
      by_cases l : ‖y-1‖ ≤ 1/2
      · exact Or.inr ⟨none,(ra y).mpr (l.trans_eq na.symm)⟩
      by_cases g : r^p ≤ ‖y‖
      · exact Or.inr ⟨some b₀,(rc y).mpr (ca.trans_le g)⟩
      obtain ⟨x,e⟩ := sv ⟨y,(lt_of_not_ge g).le,(lt_of_not_ge l).le⟩
      exact Or.inl ⟨x,congrArg i e⟩
  obtain ⟨F,cov,op,stem,cap⟩ := sew data
  refine ⟨γ,F,fun _ => rfl,fun _ _ => rfl,cov,op,fun x => (stem x).trans (eh x),
    cap none,?_,carry ga (cap none),fun b => carry gc (cap (some b))⟩
  intro b z
  rw [same]
  exact cap (some b) z

end Frontier.RudolphSphere10
end
