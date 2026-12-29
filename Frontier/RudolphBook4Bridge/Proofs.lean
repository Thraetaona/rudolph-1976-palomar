module

public import Frontier.RudolphBook4Bridge.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Graph Frontier.RudolphPatternChart
open Filter
namespace Frontier.RudolphBook4Bridge

theorem bridge : Bridge_Stmt := by
  intro k d e r D T G R B independent
  filter_upwards [graph D T B independent] with a A
  obtain ⟨g,q,H⟩ := A
  let u (t : I) (p : Torus) := R - (t:ℝ)*(R-g p)
  have lo (t p) : g p ≤ u t p :=
    le_sub_comm.mpr (mul_le_of_le_one_left (sub_nonneg.mpr (H.size p).2.le) t.property.2)
  have pos (t p) := (H.size p).1.trans_le (lo t p)
  have hi (t p) : u t p ≤ R :=
    sub_le_self _ (mul_nonneg t.property.1 (sub_nonneg.mpr (H.size p).2.le))
  have inj (p) : Function.Injective (fun t => u t p) := by
    intro s t eq
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr (H.size p).2).ne' (sub_right_inj.mp eq))
  have h₀ (p) : u 0 p = R := by simp [u]
  have h₁ (p) : u 1 p = g p := by simp [u]
  let F (x : Ann × Circle) : Point := (x.1.2,u x.1.1 (x.1.2,x.2) • (x.2:ℂ))
  have mem (x) : F x ∈ solid R :=
    (RudolphBook4Collar.norm (pos x.1.1 (x.1.2,x.2)) x.2).le.trans (hi _ _)
  let j : C(Ann × Circle,E) := ⟨G ∘ F,B.cont.comp_continuous
    (show Continuous F by unfold F u; fun_prop) mem⟩
  have ray_eq (t z w) : j ((t,z),w) = ray G (z,w) (u t (z,w)) := rfl
  refine ⟨j,q,?_,?_,?_,?_,H.base,?_⟩
  · rintro ⟨⟨s,z⟩,w⟩ ⟨⟨t,x⟩,v⟩ eq
    obtain ⟨rfl,h⟩ := Prod.mk.inj (B.inj (mem _) (mem _) eq)
    change u s (z,w) • (w:ℂ) = u t (z,v) • (v:ℂ) at h
    have e₁ := congrArg (fun x : ℂ => ‖x‖) h
    change ‖u s (z,w) • (w:ℂ)‖ = ‖u t (z,v) • (v:ℂ)‖ at e₁
    rw [RudolphBook4Collar.norm (pos _ _),RudolphBook4Collar.norm (pos _ _)] at e₁
    rw [e₁] at h
    obtain rfl : w = v := Circle.ext (smul_right_injective ℂ (pos t (z,v)).ne' h)
    rw [inj (z,w) e₁]
  · ext x
    constructor
    · intro hx
      by_cases k : x ∈ RudolphBookSatellite.outside G R
      · exact Or.inl k
      obtain ⟨⟨z,y⟩,m,rfl⟩ := (show x ∈ G '' {p | ‖p.2‖ < R} from
        by_contra fun h => k ⟨hx.1,h⟩)
      change ‖y‖ < R at m
      let p := (z,direction y)
      have eq : ray G p ‖y‖ = G (z,y) := by simp only [ray,p,decompose]
      have b := (H.cut p ‖y‖ ⟨norm_nonneg _,m.le⟩).mp (eq.symm ▸ hx)
      let t : I := ⟨(R-‖y‖)/(R-g p),div_nonneg (sub_nonneg.mpr m.le)
        (sub_nonneg.mpr (H.size p).2.le),
        (div_le_one (sub_pos.mpr (H.size p).2)).mpr (sub_le_sub_left b _)⟩
      have h : u t p = ‖y‖ := by
        change R - (R-‖y‖)/(R-g p) * (R-g p) = _
        rw [div_mul_cancel₀ _ (sub_pos.mpr (H.size p).2).ne',sub_sub_cancel]
      refine Or.inr ⟨((t,z),direction y),?_⟩
      change ray G p (u t p) = _
      rw [h,eq]
    rintro (hx|⟨⟨⟨t,z⟩,w⟩,rfl⟩)
    · exact H.sub hx
    exact (H.cut (z,w) _ ⟨(pos t _).le,hi _ _⟩).mpr (lo t _)
  · intro t z w
    have l := RudolphBook4Collar.norm (pos t (z,w)) w
    constructor
    · intro hx
      apply inj (z,w)
      change u t (z,w) = u 0 (z,w)
      rw [h₀]
      exact le_antisymm (hi _ _) (le_of_not_gt (fun h =>
        hx.2 ⟨F ((t,z),w),l.trans_lt h,rfl⟩))
    rintro rfl
    refine ⟨B.round (mem _),?_⟩
    rintro ⟨y,hy,eq⟩
    change ‖y.2‖ < R at hy
    rw [B.inj hy.le (mem ((0,z),w)) eq] at hy
    exact (l.trans (h₀ _)).not_lt hy
  · intro z w
    rw [ray_eq,h₀]
  intro w z
  obtain ⟨v,eq⟩ := H.edge z w
  exact ⟨v,by rw [ray_eq,h₁,eq]⟩

end Frontier.RudolphBook4Bridge
end
