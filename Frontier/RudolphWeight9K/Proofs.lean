module

public import Frontier.RudolphWeight9K.Statements
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9F
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphMeridianLog Frontier.RudolphSmall
  Frontier.RudolphSense8B
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


theorem onEdge {φ : X → Circle} (e : Edge X) (h : Continuous (φ ∘ e)) :
    read φ (of e) = changeArg (of (⟨φ ∘ e,h⟩ : Edge Circle)) := by
  classical
  unfold read
  rw [lift_apply_of,dite_eq_left h]

theorem equalRead {φ ψ : X → Circle} (e : Edge X) (h : ∀ t, φ (e t) = ψ (e t)) :
    read φ (of e) = read ψ (of e) := by
  classical
  unfold read
  rw [lift_apply_of,lift_apply_of,show φ ∘ e = ψ ∘ e from funext h]

theorem readPush {φ : Y → Circle} (f : C(X,Y)) (c : C₁ X) :
    read φ (push₁ f c) = read (φ ∘ f) c := by
  suffices h : (read φ).comp (push₁ f) = read (φ ∘ f) from DFunLike.congr_fun h _
  apply lift_ext
  intro e
  change read φ (of (f.comp e)) = _
  classical
  unfold read
  rw [lift_apply_of,lift_apply_of]
  rfl

theorem closedRead {φ : X → Circle} {t : Tri X} (h : Continuous (φ ∘ t)) :
    read φ (boundary2 (of t)) = 0 := by
  let F : Tri Circle := ⟨φ ∘ t,h⟩
  have he (e : Edge Δ2) : read φ (of (t.comp e)) = changeArg (of (F.comp e)) :=
    onEdge (t.comp e) (h.comp e.continuous)
  rw [boundary2,lift_apply_of,map_sub,map_add]
  have q := cycles (of F)
  rw [boundary2,lift_apply_of,map_sub,map_add] at q
  have a := he (e01 (ContinuousMap.id Δ2))
  have b := he (e12 (ContinuousMap.id Δ2))
  have c := he (e02 (ContinuousMap.id Δ2))
  exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) a b) c).trans q

private def test (U : Set X) (θ : X → Circle) : C₂ X →+ ℝ := by
  classical
  exact lift fun t => if ∀ x, t x ∈ U then read θ (boundary2 (of t)) else 0

private theorem yes {U : Set X} (θ : X → Circle) (t : Tri X) (ht : ∀ x, t x ∈ U) :
    test U θ (of t) = read θ (boundary2 (of t)) := by
  classical
  unfold test
  rw [lift_apply_of,ite_eq_left ht]

private theorem no {x : X} {U : Set X} {θ : X → Circle} (ct : ContinuousOn θ (U \ {x}))
    (t : Tri X) (ht : ∀ z, t z ≠ x) : test U θ (of t) = 0 := by
  classical
  unfold test
  rw [lift_apply_of]
  split
  next h => exact closedRead (ct.comp_continuous t.continuous (fun z => ⟨h z,ht z⟩))
  rfl

private theorem misses {x : X} {U : Set X} {θ : X → Circle} (ct : ContinuousOn θ (U \ {x}))
    (f : C(Y,X)) (hf : ∀ b, f b ≠ x) (c : C₂ Y) : test U θ (push₂ f c) = 0 := by
  induction c using FreeAddCommGroup.induction_on with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih jh => simp [ih,jh]
  | of t => exact no ct (f.comp t) fun z => hf _

private theorem inside {U : Set X} (θ : X → Circle) (f : C(Y,X)) (hf : ∀ b, f b ∈ U) (c : C₂ Y) :
    test U θ (push₂ f c) = read θ (boundary2 (push₂ f c)) := by
  induction c using FreeAddCommGroup.induction_on with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih jh => simp [ih,jh]
  | of t => exact yes θ (f.comp t) fun z => hf _

private theorem smallBoundary [T1Space Y] {x : Y} {U : Set Y} (op : IsOpen U) (hx : x ∈ U)
    {θ : Y → Circle} (ct : ContinuousOn θ (U \ {x})) (b : C₃ Y)
    (h : boundary3 b ∈ small {x}ᶜ U Δ2) : test U θ (boundary3 b) = 0 := by
  have cv : ({x}ᶜ : Set Y) ∪ U = univ := eq_univ_of_forall fun y =>
    (em (y = x)).symm.imp_right fun (e : y = x) => e.symm ▸ hx
  obtain ⟨z,hz,he⟩ := (RudolphSmall.split _ _ isClosed_singleton.isOpen_compl op cv).2 b h
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp hz
  change push₃ (inc {x}ᶜ) u + push₃ (inc U) v = z at e
  rw [← he,← e,map_add,natural₃,natural₃,map_add,
    misses ct (inc {x}ᶜ) (fun a => a.property),inside θ (inc U) (fun a => a.property),
    natural₂,zero₂,map_zero,map_zero,add_zero]

private theorem reduce [T1Space Y] {x : Y} {U : Set Y} (op : IsOpen U) (hx : x ∈ U)
    {θ : Y → Circle} (ct : ContinuousOn θ (U \ {x}))
    {f : C(X,Y)} {φ : X → Circle} {c : C₂ X} (loc : Local x U θ f φ c)
    {r : C₂ Y} (off : Off {x} r (push₂ f c)) :
    ∃ t ∈ small {x}ᶜ U Δ2, (∃ b, r - t = boundary3 b) ∧ test U θ t = read φ (boundary2 c) := by
  classical
  let V := f ⁻¹' ({x}ᶜ : Set Y)
  let W := f ⁻¹' U
  have cv : V ∪ W = univ := eq_univ_of_forall fun y =>
    (em (f y = x)).symm.imp_right fun (e : f y = x) => show f y ∈ U from e.symm ▸ hx
  obtain ⟨co,agree,⟨k,hk⟩,fill⟩ := loc
  have sm : boundary2 c ∈ small V W I :=
    AddSubgroup.mem_sup.mpr ⟨_,⟨k,rfl⟩,_,⟨0,rfl⟩,by rw [map_zero,add_zero];exact hk⟩
  obtain ⟨z,hz,hc⟩ := (RudolphSmall.split V W (isClosed_singleton.isOpen_compl.preimage f.continuous)
    (op.preimage f.continuous) cv).1 c sm
  obtain ⟨a,ha⟩ := fill (c-z) (by rw [map_sub,hc,sub_self])
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp hz
  change push₂ (inc V) u + push₂ (inc W) v = z at e
  obtain ⟨w,b,hb⟩ := off
  let i : C(↥V,↥({x}ᶜ : Set Y)) := ⟨fun t => ⟨f t.val,t.property⟩,by fun_prop⟩
  let j : C(↥W,↥U) := ⟨fun t => ⟨f t.val,t.property⟩,by fun_prop⟩
  let t := push₂ (inc {x}ᶜ) (w + push₂ i u) + push₂ (inc U) (push₂ j v)
  have smt : t ∈ small {x}ᶜ U Δ2 :=
    AddSubgroup.mem_sup.mpr ⟨_,⟨w + push₂ i u,rfl⟩,_,⟨push₂ j v,rfl⟩,rfl⟩
  have ht : t = push₂ (inc {x}ᶜ) w + push₂ f z := by
    unfold t
    rw [← e,map_add,map_add,add_assoc,RudolphDeck5.comp,RudolphDeck5.comp,
      RudolphDeck5.comp,RudolphDeck5.comp]
    rfl
  refine ⟨t,smt,⟨b + push₃ f a,?_⟩,?_⟩
  · rw [ht,map_add,natural₃,ha,map_sub,show boundary3 b = r - push₂ f c - push₂ (inc {x}ᶜ) w by
      rw [hb,add_sub_cancel_left]]
    abel
  let ψ (t : X) := if f t = x then θ x else φ t
  have av (z : C₁ ↥V) : read ψ (push₁ (inc V) z) = read φ (push₁ (inc V) z) := by
    rw [readPush,readPush,show ψ ∘ inc V = φ ∘ inc V from
      funext fun t => ite_eq_right (show f t.val ≠ x from t.property)]
  have ag : θ ∘ (f.comp (inc W)) = ψ ∘ inc W := by
    funext t
    change θ (f t.val) = if f t.val = x then θ x else φ t.val
    split
    next h => rw [h]
    next h => exact agree _ t.property h
  have miss (c : C₂ ↥V) : read ψ (boundary2 (push₂ (inc V) c)) = 0 := by
    rw [natural₂,av,readPush]
    have con : Continuous (φ ∘ (inc V)) := co.comp_continuous
      (inc V).continuous (fun t => t.property)
    induction c using FreeAddCommGroup.induction_on with
    | zero => simp
    | neg _ ih => simp [ih]
    | add _ _ ih jh => simp [ih,jh]
    | of t => exact closedRead (con.comp t.continuous)
  rw [ht,map_add,misses ct (inc {x}ᶜ) (fun a => a.property),zero_add,
    ← hk,← av,hk,← hc,← e,map_add,map_add,map_add,map_add,
    RudolphDeck5.comp,RudolphDeck5.comp,misses ct (f.comp (inc V)) (fun a => a.property),
    inside θ (f.comp (inc W)) (fun a => a.property),miss,natural₂,natural₂,readPush,ag,readPush]

theorem compare : Local_Stmt := by
  intro X Y Z _ _ _ _ x U op hx θ ct f φ c lc g ψ d ld r oc od
  obtain ⟨u,hu,⟨a,ha⟩,ea⟩ := reduce op hx ct lc oc
  obtain ⟨v,hv,⟨b,hb⟩,eb⟩ := reduce op hx ct ld od
  have eq : boundary3 (b-a) = u-v := by rw [map_sub,← ha,← hb];abel
  have he := smallBoundary op hx ct (b-a) (by rw [eq]; exact sub_mem hu hv)
  rw [eq,map_sub,ea,eb,sub_eq_zero] at he
  exact he

end Frontier.RudolphWeight9F
end

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9G
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9F Frontier.RudolphMeridianLog
  Frontier.RudolphPatternFlow Frontier.RudolphSense8B
open Filter
variable {Y B : Type} [TopologicalSpace Y] {A : Set Y} {γ : B → C(Circle,↥A)}


theorem atBoundary : ∃ c : C₁ ↥{t : Δ2 | ¬strict t},
    push₁ (inc _) c = boundary2 (of (ContinuousMap.id Δ2)) ∧ boundary1 c = 0 := by
  let f := ContinuousMap.id Δ2
  let A := {t : Δ2 | ¬strict t}
  let a : Edge ↥A := ⟨fun s => ⟨e01 f s,by simp [A,strict,f,e01]⟩,by fun_prop⟩
  let b : Edge ↥A := ⟨fun s => ⟨e12 f s,by simp [A,strict,f,e12]⟩,by fun_prop⟩
  let d : Edge ↥A := ⟨fun s => ⟨e02 f s,by simp [A,strict,f,e02]⟩,by fun_prop⟩
  let c := of a + of b - of d
  have eq : push₁ (inc A) c = boundary2 (of f) := by
    unfold c
    rw [map_sub,map_add,boundary2,lift_apply_of]; rfl
  refine ⟨c,eq,?_⟩
  apply RudolphCohom6Chain.inject_points (inc A) Subtype.val_injective
  rw [← natural₁,eq,zero₁,map_zero]

private lemma hom {X : Type} [TopologicalSpace X] {φ ψ : X → Circle}
    (H : C(I × X,Circle)) (h : ∀ x, H (0,x) = φ x) (k : ∀ x, H (1,x) = ψ x)
    (c : C₁ X) (cy : boundary1 c = 0) : read φ c = read ψ c := by
  let f : C(X,Circle) := ⟨φ,by rw [← funext h];fun_prop⟩
  let g : C(X,Circle) := ⟨ψ,by rw [← funext k];fun_prop⟩
  let J : f.Homotopy g := ⟨H,h,k⟩
  have e (a : C(X,Circle)) : read a = changeArg.comp (push₁ a) := by
    apply lift_ext
    intro p
    exact onEdge p (a.continuous.comp p.continuous)
  have hb := cycles (prism₁ J c)
  rw [prismLaw₁,cy,map_zero,sub_zero,map_sub,sub_eq_zero] at hb
  change read f c = read g c
  rw [e,e]
  exact hb.symm

theorem segment (s : I) (t u : Δ2) : ∃ z : Δ2,
    (z.val.1:ℝ) = (1-s.val)*t.val.1+s.val*u.val.1 ∧
    (z.val.2:ℝ) = (1-s.val)*t.val.2+s.val*u.val.2 := by
  let mix (x y : I) : I := ⟨(1-s.val)*x+s.val*y,
    by constructor <;> nlinarith [s.2.1,s.2.2,x.2.1,x.2.2,y.2.1,y.2.2]⟩
  exact ⟨⟨(mix t.val.1 u.val.1,mix t.val.2 u.val.2),
    show (1-s.val)*t.val.2+s.val*u.val.2 ≤ (1-s.val)*t.val.1+s.val*u.val.1 from
      add_le_add (mul_le_mul_of_nonneg_left t.property (sub_nonneg.mpr s.2.2))
        (mul_le_mul_of_nonneg_left u.property s.2.1)⟩,rfl,rfl⟩

theorem path (t u : Δ2) (ht : strict t) (hu : strict u) :
    ∃ l : C(I,Δ2), l 0 = t ∧ l 1 = u ∧ ∀ s, strict (l s) := by
  choose l a b using fun s => segment s t u
  have cl : Continuous l := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · apply continuous_induced_rng.mpr
      change Continuous (fun s => ((l s).val.1:ℝ))
      simp_rw [a]
      fun_prop
    apply continuous_induced_rng.mpr
    change Continuous (fun s => ((l s).val.2:ℝ))
    simp_rw [b]
    fun_prop
  refine ⟨⟨l,cl⟩,?_,?_,?_⟩
  · exact RudolphTiles8Sphere.deltaExt (by simpa [RudolphTiles8Sphere.X] using a 0) (by simpa [RudolphTiles8Sphere.Y] using b 0)
  · exact RudolphTiles8Sphere.deltaExt (by simpa [RudolphTiles8Sphere.X] using a 1) (by simpa [RudolphTiles8Sphere.Y] using b 1)
  intro s
  change strict (l s)
  rw [strict,a,b]
  rcases ht with ⟨e,f,g⟩
  rcases hu with ⟨i,j,k⟩
  have pos {x y : ℝ} (x0 : 0 < x) (y0 : 0 < y) : 0 < (1-s.val)*x+s.val*y := by
    rcases eq_or_lt_of_le s.2.1 with v|v
    · rw [← v];simpa
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) x0.le) (mul_pos v y0)
  exact ⟨pos e i,by linarith [pos (sub_pos.mpr f) (sub_pos.mpr j)],
    by linarith [pos (sub_pos.mpr g) (sub_pos.mpr k)]⟩

theorem constantIndex : Index_Stmt := by
  intro K inj t u ht hu
  obtain ⟨l,h0,h1,hl⟩ := path t u ht hu
  obtain ⟨c,eq,cy⟩ := atBoundary
  unfold index
  rw [← eq,readPush,readPush]
  let g := fun x : I × ↥{t : Δ2 | ¬strict t} => K x.2.val - K (l x.1)
  have nz (x) : g x ≠ 0 := sub_ne_zero.mpr (fun e => x.2.property ((inj e).symm ▸ hl _))
  exact hom ⟨_,direction_cont (show Continuous g by unfold g;fun_prop) nz⟩
    (by intro a; simp [g,h0,inc]) (by intro a; simp [g,h1,inc]) c cy

theorem diskRead : Disk_Stmt := by
  classical
  rintro Y B _ _ A γ r m ⟨u,v,g,e,h,_⟩ b z
  let x := disk γ b z
  let V : Set (Space γ) := {x}ᶜ
  let i : C(↥A,↥V) := ⟨fun y => ⟨base γ y,by intro bad; change base γ y = disk γ b z at bad; cases bad⟩,
    by exact continuous_induced_rng.mpr (closes γ).continuous⟩
  have mem (c : B) (ne : c ≠ b) (w : Disc) : face γ c w ∈ V := by
    intro eq
    change fill γ c w = disk γ b z at eq
    unfold RudolphCaps5Glue.fill at eq
    split at eq
    · exact ne (RudolphCaps5Glue.inject eq).1
    cases eq
  let j (c : B) (ne : c ≠ b) : C(Disc,↥V) :=
    ⟨fun w => ⟨face γ c w,mem c ne w⟩,by fun_prop⟩
  let a (c : B) := if h : c = b then (0 : C₂ ↥V) else push₂ (j c h) (v c)
  have p (c) : push₂ (inc V) (a c) = push₂ (face γ c) (v c) -
      (if c = b then push₂ (face γ c) (v c) else 0) := by
    by_cases en : c = b
    · simp [en,a]
    simp only [a,en,↓reduceDIte,↓reduceIte,sub_zero,RudolphDeck5.comp]
    rfl
  refine ⟨v b,⟨push₂ i u + ∑ c, a c,g,?_⟩,h b⟩
  have e1 : push₂ (inc V) (push₂ i u) = push₂ (attach γ) u := by rw [RudolphDeck5.comp];rfl
  change _ = push₂ (inc V) _ + _
  simp only [map_add,e1,map_sum,p,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,← e,capped]
  abel

theorem increment : Increment_Stmt := by
  intro a q nq m
  rw [map_zsmul,map_zsmul,readPush,zsmul_eq_mul]
  congr 1
  let w (x : I × Circle) : Disc := ⟨(x.1:ℝ) • (x.2:ℂ),by
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_nonneg x.1.2.1]
    exact x.1.2.2⟩
  have cw : Continuous w := by unfold w;fun_prop
  let g (x : I × Circle) := ((x.2:ℂ) - (x.1:ℝ) • a.val) * q (w x)
  have n (x) : g x ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (nq _)
    intro e
    have h := congrArg Norm.norm e
    rw [Circle.norm_coe,norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.2.1] at h
    exact (ne_of_lt ((mul_le_of_le_one_left (norm_nonneg a.val) x.1.2.2).trans_lt a.2)) h.symm
  let o : Disc := ⟨0,by simp⟩
  let f := fun z : Circle => z * direction (q o)
  have hc : boundary1 loop = 0 := by
    change of (turn 1) - of (turn 0) = 0
    rw [turn.target,turn.source,sub_self]
  rw [← hom (φ := f) (ψ := germ a q ∘ perim)
    ⟨_,direction_cont (show Continuous g by unfold g;fun_prop) n⟩
    (by intro z; change direction (g (0,z)) = f z
        simp only [g,show ((0:I):ℝ) = 0 from rfl,zero_smul,sub_zero,direction_mul _ (nq _)]
        rw [show w (0,z) = o by apply Subtype.ext; simp [w,o]])
    (by intro z; change direction (g (1,z)) = germ a q (perim z)
        simp only [g,show ((1:I):ℝ) = 1 from rfl,one_smul]
        rw [show w (1,z) = perim z by apply Subtype.ext; simp [w,perim,edge]];rfl)
    loop hc]
  obtain ⟨δ,hδ⟩ := Circle.exp_surjective (direction (q o))
  rw [loop,onEdge _ (show Continuous (f ∘ turn.toContinuousMap) by unfold f;fun_prop)]
  rw [delta _ (⟨fun t => 2 * Real.pi * (t:ℝ) + δ,by fun_prop⟩ : Edge ℝ)
    (by intro t; change Circle.exp (2 * Real.pi * (t:ℝ) + δ) = turn t * direction (q o)
        rw [Circle.exp_add,hδ];rfl)]
  simp

end Frontier.RudolphWeight9G
end

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9H
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9F Frontier.RudolphWeight9G
  Frontier.RudolphPatternFlow Frontier.RudolphSense8B Frontier.RudolphTiles8Pair
  Frontier.RudolphTiles8Lift Frontier.RudolphFold8
open Filter
variable {Y B ι Z : Type} [TopologicalSpace Y] {A : Set Y} {γ : B → C(Circle,↥A)}
  [TopologicalSpace Z]


private theorem selected {X : Type} [TopologicalSpace X] [Fintype ι]
    {F : C(X,Z)} {d e : Tri Z} {h : C(Z,Δ2)} {p n : ι → Tri X}
    (fd : Fold d e h) (fp : Faces F d p) (fn : Faces F e n)
    {x : X} {t : Δ2} (ht : strict t) (hx : F x = d t) :
    ∃ i : ι, p i t = x ∧ Off {x} (RudolphTile8.cycle p n) (of (p i)) := by
  classical
  have reg : regular t := by
    rcases ht with ⟨a,b,c⟩
    unfold regular
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨i,hi,uniq⟩ := fp.2 t reg x hx
  have miss (j : ι) (ne : j ≠ i) (u : Δ2) : p j u ≠ x := by
    intro h'
    have eq : d u = d t := by rw [← fp.1 j,h',hx]
    have z : u = t := by rw [← fd.1 u,eq,fd.1]
    exact ne (uniq j (z ▸ h'))
  have other (j : ι) (u : Δ2) : n j u ≠ x := by
    intro h'
    have eq : e u = d t := by rw [← fn.1 j,h',hx]
    have z : u = t := by rw [← fd.2.1 u,eq,fd.1]
    subst u
    rcases fd.2.2.2 _ eq.symm with bad|bad|bad
    · exact ht.1.ne' bad
    · exact ht.2.2.ne bad
    exact ht.2.1.ne' bad
  let V : Set X := {x}ᶜ
  let a (j : ι) (ne : j ≠ i) : Tri ↥V :=
    ⟨fun u => ⟨p j u,miss j ne u⟩,(p j).continuous.subtype_mk _⟩
  let b (j : ι) : Tri ↥V :=
    ⟨fun u => ⟨n j u,other j u⟩,(n j).continuous.subtype_mk _⟩
  let r (j : ι) := if q : j = i then (0 : C₂ ↥V) else of (a j q)
  have ep (j : ι) : push₂ (inc V) (r j) = of (p j) - (if j = i then of (p j) else 0) := by
    by_cases q : j = i
    · simp [r,q]
    simp only [r,q,↓reduceDIte,↓reduceIte,sub_zero]
    rfl
  have en (j : ι) : push₂ (inc V) (of (b j)) = of (n j) := rfl
  refine ⟨i,hi,(∑ j, r j) - ∑ j, of (b j),0,?_⟩
  change _ = push₂ (inc V) _ + _
  simp only [map_sub,map_sum,ep,en,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,map_zero,RudolphTile8.cycle]
  abel

private theorem discBounds (v : C₂ Disc) (hv : boundary2 v = 0) : ∃ b, boundary3 b = v := by
  let o : Disc := ⟨0,by simp⟩
  let H : (ContinuousMap.const Disc o).Homotopy (ContinuousMap.id Disc) := {
    toFun := fun x => ⟨(x.1:ℝ) • x.2.val, by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) x.1.2.2).trans x.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => Subtype.ext (by simp [o])
    map_one_left := fun _ => Subtype.ext (by simp) }
  exact contract₂ o H v hv

private theorem triBounds (v : C₂ Δ2) (hv : boundary2 v = 0) : ∃ b, boundary3 b = v := by
  let o : Δ2 := ⟨(0,0),le_rfl⟩
  let H : (ContinuousMap.const Δ2 o).Homotopy (ContinuousMap.id Δ2) := {
    toFun := fun x => ⟨(x.1*x.2.val.1,x.1*x.2.val.2),
      show (x.1:ℝ)*x.2.val.2 ≤ (x.1:ℝ)*x.2.val.1 from
        mul_le_mul_of_nonneg_left x.2.property x.1.2.1⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => by simp [o]
    map_one_left := fun _ => by simp }
  exact contract₂ o H v hv

private theorem atPoint [Fintype B] [Fintype ι] [T2Space (Space γ)]
    {F : C(Space γ,Z)} {d e : Tri Z} {h : C(Z,Δ2)} {p n : ι → Tri (Space γ)}
    (fd : Fold d e h) (fp : Faces F d p) (fn : Faces F e n)
    (κ : Z → ℂ) (ck : Continuous (κ ∘ d)) (ik : Function.Injective (κ ∘ d))
    {m : B → ℤ} (dm : Degrees γ (RudolphTile8.cycle p n) m)
    (b : B) (st : Spot F d κ b) :
    ∃ t : Δ2, strict t ∧ index ⟨κ ∘ d,ck⟩ t = (m b:ℝ) * (2 * Real.pi) := by
  obtain ⟨t,a,q,ht,hx,nq,germEq⟩ := st
  obtain ⟨i,hi,ot⟩ := selected fd fp fn ht hx
  obtain ⟨v,ov,ev⟩ := diskRead dm b a
  let x := disk γ b a
  let K : C(Δ2,ℂ) := ⟨κ ∘ d,ck⟩
  let θ (w : Space γ) := direction (κ (F w) - κ (d t))
  obtain ⟨W,sub,op,aw⟩ := mem_nhds_iff.mp germEq
  let U := disk γ b '' W
  have ou : IsOpen U := (chart γ b).isOpenMap _ op
  have xu : x ∈ U := ⟨a,aw,rfl⟩
  have meet (w : Disc) (hw : face γ b w ∈ U) : θ (face γ b w) = germ a q w := by
    obtain ⟨z,hz,h⟩ := hw
    have e : w = includeCore z := by
      change disk γ b z = fill γ b w at h
      unfold RudolphCaps5Glue.fill at h
      split at h
      · exact Subtype.ext (congrArg (fun v : Core => v.val) (RudolphCaps5Glue.inject h).2.symm)
      cases h
    rw [← h,e]
    exact congrArg direction (sub hz)
  have ct : ContinuousOn θ (U \ {x}) := by
    let P := U \ {x}
    let k : C(Core,Space γ) := ⟨disk γ b,(chart γ b).continuous⟩
    obtain ⟨w,hw⟩ := descend (inc P) k (chart γ b).isEmbedding (by
      intro z
      obtain ⟨a,_,ha⟩ := z.property.1
      exact ⟨a,ha⟩)
    let l (z : ↥P) := includeCore (w z)
    have cl : Continuous l := by unfold l includeCore; fun_prop
    have eq (z : ↥P) : face γ b (l z) = z.val :=
      (fillCore b (w z)).trans (DFunLike.congr_fun hw z)
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : ↥P => θ z.val)
    have same : (fun z : ↥P => θ z.val) = (fun z => germ a q (l z)) := by
      funext z
      rw [← meet _ (by rw [eq];exact z.property.1),eq]
    rw [same]
    apply direction_cont (by fun_prop)
    intro z
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (nq _)
    intro bad
    have we : w z = a := Subtype.ext bad
    exact z.property.2 ((DFunLike.congr_fun hw z).symm.trans (congrArg k we))
  let ψ (z : Δ2) := direction (K z - K t)
  have pt : Function.Injective (p i) := by
    intro a' b' ab
    rw [← fd.1 a',← fd.1 b',← fp.1 i,← fp.1 i,ab]
  have lt : Local x U θ (p i) ψ (of (ContinuousMap.id Δ2)) := by
    refine ⟨?_,?_,?_,triBounds⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      apply direction_cont (by fun_prop)
      intro z
      exact sub_ne_zero.mpr (fun e => z.property ((congrArg (p i) (ik e)).trans hi))
    · intro z _ _
      unfold θ
      rw [fp.1];rfl
    obtain ⟨c,eq,_⟩ := atBoundary
    have le : {z : Δ2 | ¬strict z} ⊆ (p i) ⁻¹' ({x}ᶜ : Set (Space γ)) := by
      intro z hz bad
      exact hz ((pt (Eq.trans bad hi.symm)).symm ▸ ht)
    refine ⟨push₁ (ContinuousMap.inclusion le) c,?_⟩
    rw [cp₁];exact eq
  have lv : Local x U θ (face γ b) (germ a q) v := by
    refine ⟨?_,fun z hz _ => meet z hz,?_,discBounds⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      apply direction_cont (by fun_prop)
      intro z
      refine mul_ne_zero (sub_ne_zero.mpr ?_) (nq _)
      intro e
      exact z.property ((congrArg (face γ b) (show z.val = includeCore a from Subtype.ext e)).trans
        (fillCore b a))
    let j : C(Circle,↥((face γ b) ⁻¹' ({x}ᶜ : Set (Space γ)))) :=
      ⟨fun y => ⟨perim y,by
        intro bad
        change fill γ b (edge y) = disk γ b a at bad
        rw [fillEdge] at bad
        cases bad⟩,by fun_prop⟩
    refine ⟨push₁ j (m b • loop),?_⟩
    rw [cp₁,ev];rfl
  have e := RudolphWeight9F.compare x ou xu θ ct _ _ _ lt _ _ _ lv _ ot ov
  rw [ev,increment a q nq] at e
  exact ⟨t,ht,e⟩

theorem constant : Constant_Stmt := by
  intro Y B ι Z _ _ _ _ _ A γ _ C F d e h p n fd fp fn hc κ ck ik st
  obtain ⟨m,hm⟩ := degrees C _ hc
  choose t ht he using fun b => atPoint fd fp fn κ ck ik hm b (st b)
  have all (b c : B) : m b = m c := by
    have x := constantIndex (K := ⟨_,ck⟩) ik (ht b) (ht c)
    rw [he,he] at x
    exact_mod_cast mul_right_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity) x
  cases isEmpty_or_nonempty B with
  | inl e => exact ⟨0,(show m = fun _ => 0 from funext fun b => isEmptyElim b) ▸ hm⟩
  | inr e =>
    obtain ⟨b⟩ := e
    exact ⟨m b,(show m = fun _ => m b from funext fun c => all c b) ▸ hm⟩

end Frontier.RudolphWeight9H
end

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9I
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9G Frontier.RudolphFold8 Frontier.RudolphTiles8Sphere Filter
open scoped OnePoint


private theorem lensCont (v : ℂ) (z : R) (hz : z ≠ (v:R)) : ContinuousAt (lens v) z := by
  induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty',coclosedCompact_eq_cocompact]
    have h : Tendsto (fun w : ℂ => w - v) (cocompact ℂ) (Bornology.cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      simp only [sub_eq_add_neg]
      exact (Homeomorph.addRight (-v)).isClosedEmbedding.tendsto_cocompact
    exact tendsto_inv₀_cobounded.comp h
  | coe w =>
    rw [OnePoint.continuousAt_coe]
    exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr fun h =>
      hz (congrArg (fun t : ℂ => (t : R)) h))

private theorem lensInj (v : ℂ) : InjOn (lens v) ({(v:R)}ᶜ : Set R) := by
  intro z hz t ht h
  induction z using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have eq : (w - v)⁻¹ = 0 := h.symm
      exact (ht (congrArg (fun r : ℂ => (r : R)) (sub_eq_zero.mp (inv_eq_zero.mp eq)))).elim
  | coe w =>
    induction t using OnePoint.rec with
    | infty =>
      have eq : (w-v)⁻¹ = 0 := h
      exact (hz (congrArg (fun r : ℂ => (r : R)) (sub_eq_zero.mp (inv_eq_zero.mp eq)))).elim
    | coe u =>
      have eq : (w-v)⁻¹ = (u-v)⁻¹ := h
      exact congrArg (fun r : ℂ => (r : R)) (sub_left_inj.mp (inv_injective eq))

private def centre : Δ2 := ⟨(⟨2/3,by constructor <;> norm_num⟩,
    ⟨1/3,by constructor <;> norm_num⟩),show (1:ℝ)/3 ≤ 2/3 by norm_num⟩

private theorem cs : strict centre := by norm_num [strict,centre]

theorem puncture : Lens_Stmt := by
  intro d e h fd hi
  have ne : e centre ≠ ∞ := by
    intro eq
    have h0 := fd.2.1 centre
    rw [eq,hi] at h0
    exact (show infV ≠ centre by
      intro hc
      exact cs.2.2.ne' (show (1:ℝ) = centre.val.1 from congrArg
        (fun u : Δ2 => (u.val.1 : ℝ)) hc)) h0
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp ne
  have miss (t) : d t ≠ (v:R) := by
    intro q
    rw [hv] at q
    have z : t = centre := by rw [← fd.1 t,q,fd.2.1]
    subst t
    rcases fd.2.2.2 _ q with bad|bad|bad
    · exact cs.1.ne' bad
    · exact cs.2.2.ne bad
    exact cs.2.1.ne' bad
  refine ⟨v,continuous_iff_continuousAt.mpr fun t =>
    (lensCont v _ (miss t)).comp (d.continuous.continuousAt),?_,miss⟩
  intro t w eq
  exact (Function.LeftInverse.injective fd.1) (lensInj v (miss t) (miss w) eq)

theorem slope : Slope_Stmt := by
  intro a f b hd hb df
  let h := dslope f a.val
  have ch : ContinuousAt h a.val := continuousAt_dslope_same.mpr hd.differentiableAt
  have en : ∀ᶠ z in 𝓝 a.val, ContinuousAt h z ∧ h z ≠ 0 := by
    have nz : h a.val ≠ 0 := by simpa only [h,dslope_same,hd.deriv] using hb
    filter_upwards [df,ch.eventually_ne nz] with z dz ne
    refine ⟨?_,ne⟩
    by_cases e : z = a.val
    · subst z;exact ch
    exact (continuousAt_dslope_of_ne e).mpr dz.continuousAt
  obtain ⟨δ,hd',sub⟩ := Metric.mem_nhds_iff.mp en
  let ε := δ/2
  have he : 0 < ε := by unfold ε;positivity
  let g (z : Disc) := a.val + (ε / max ε ‖z.val - a.val‖) • (z.val - a.val)
  have pos (z : Disc) : 0 < max ε ‖z.val - a.val‖ := he.trans_le (le_max_left _ _)
  have cg : Continuous g := by
    unfold g
    fun_prop (disch := intro z;exact (pos z).ne')
  have small (z : Disc) : g z ∈ Metric.ball a.val δ := by
    rw [Metric.mem_ball,dist_eq_norm]
    unfold g
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos he (pos z))]
    refine lt_of_le_of_lt ?_ (show ε < δ by unfold ε;linarith)
    rw [div_mul_eq_mul_div,div_le_iff₀ (pos z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) he.le
  let q : C(Disc,ℂ) := ⟨h ∘ g,continuous_iff_continuousAt.mpr fun z =>
    (sub (small z)).1.comp cg.continuousAt⟩
  refine ⟨q,fun z => (sub (small z)).2,?_⟩
  have u := (continuous_subtype_val (p := fun z : ℂ => ‖z‖ < 1)).continuousAt (x := a)
  filter_upwards [u.preimage_mem_nhds (Metric.ball_mem_nhds _ he)] with z hz
  have hz' : ‖z.val - a.val‖ < ε := by rw [← dist_eq_norm];exact hz
  have eq : g (includeCore z) = z.val := by
    change a.val + (ε / max ε ‖z.val-a.val‖) • (z.val-a.val) = _
    rw [max_eq_left hz'.le,div_self he.ne',one_smul,add_sub_cancel]
  change _ = _ * h (g (includeCore z))
  rw [eq,← smul_eq_mul,show h = dslope f a.val from rfl,sub_smul_dslope]

theorem near : Near_Stmt := by
  intro t U op ht
  choose l a b using fun s => RudolphWeight9G.segment s t centre
  have cl : Continuous l := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · apply continuous_induced_rng.mpr
      change Continuous (fun s => ((l s).val.1:ℝ))
      simp_rw [a]
      fun_prop
    apply continuous_induced_rng.mpr
    change Continuous (fun s => ((l s).val.2:ℝ))
    simp_rw [b]
    fun_prop
  have hz : l 0 = t := deltaExt (by simpa [X] using a 0) (by simpa [Y] using b 0)
  have ex : ∃ s : I, l s ∈ U ∧ 0 < (s:ℝ) := by
    by_contra! bad
    have sub : l ⁻¹' U ⊆ {(0:I)} := fun s hs => Subtype.ext (le_antisymm (bad s hs) s.2.1)
    have h : IsClopen (l ⁻¹' U) :=
      ⟨((Set.finite_singleton _).subset sub).isClosed,op.preimage cl⟩
    have all := h.eq_univ ⟨0,show l 0 ∈ U by rwa [hz]⟩
    exact one_ne_zero (show (1:I) = 0 from sub (by rw [all];exact mem_univ _))
  obtain ⟨s,hs,hp⟩ := ex
  refine ⟨l s,hs,?_⟩
  rw [strict,a,b]
  have pos {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 < y) : 0 < (1-s.val)*x+s.val*y :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) x0) (mul_pos hp y0)
  have b1 : (t.val.2:ℝ) ≤ t.val.1 := t.property
  have p1 := pos (sub_nonneg.mpr b1) (sub_pos.mpr cs.2.1)
  have p2 := pos (sub_nonneg.mpr t.val.1.2.2) (sub_pos.mpr cs.2.2)
  exact ⟨pos t.val.2.2.1 cs.1,by linarith,by linarith⟩

end Frontier.RudolphWeight9I
end

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9J
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9G Frontier.RudolphWeight9H
  Frontier.RudolphWeight9I Frontier.RudolphLabels9 Frontier.RudolphTiles8Sphere
  Frontier.RudolphTiles8Pair Frontier.RudolphBridge8 Frontier.RudolphTiles8Lift
  Frontier.RudolphPatternFlow Filter
open scoped OnePoint


private theorem markDeriv (c : Mark) (a : ℂ) (ha : a ≠ 0) (m : ℕ) (hm : 0 < m)
    {w : ℂ} (hw : w ≠ 0) : ∃ u : ℂ, HasDerivAt (fun z => atMark c (a*z^m)) u w ∧ u ≠ 0 := by
  have hd := (hasDerivAt_pow m w).const_mul a
  have dn : a * ((m:ℂ)*w^(m-1)) ≠ 0 := mul_ne_zero ha
    (mul_ne_zero (by exact_mod_cast hm.ne') (pow_ne_zero _ hw))
  cases c with
  | zero => exact ⟨_,hd,dn⟩
  | one => exact ⟨_,hd.const_add 1,dn⟩
  | pole =>
    have ne := mul_ne_zero ha (pow_ne_zero m hw)
    exact ⟨_,hd.inv ne,div_ne_zero (neg_ne_zero.mpr dn) (pow_ne_zero _ ne)⟩

theorem constant : Constant_Stmt := by
  classical
  rintro Y B _ _ _ U γ _ F w ι _ A B' perm p n C
    ⟨_,both,_,_,_,_,d,e,h,fd,fp,fn,h0,h1,hi,above,below⟩ H
  let atlas : Atlas d e h := ⟨fd,h0,h1,hi,above,below⟩
  obtain ⟨v,ck,ik,miss⟩ := puncture fd hi
  refine RudolphWeight9H.constant C fd fp fn (RudolphBridge8.boundary both) (lens v) ck ik ?_
  intro b
  obtain ⟨c,gg⟩ := H b
  obtain ⟨i,hh⟩ := (incidence atlas fp (chart γ b) gg).1
  have center : p i (h (pointAt c)) = disk γ b RudolphCaps5Glue.zero := (Finset.mem_filter.mp hh).2
  obtain ⟨fc,m,a,ε,hm,ha,hε,law⟩ := gg
  let V := {z : Core | ‖z.val‖ < ε}
  have op : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have ov : RudolphCaps5Glue.zero ∈ V := by simpa [V,RudolphCaps5Glue.zero]
  let W := (p i) ⁻¹' (disk γ b '' V)
  have ow : IsOpen W := ((chart γ b).isOpenMap V op).preimage (p i).continuous
  obtain ⟨t,⟨z,hz,ez⟩,ht⟩ := near (h (pointAt c)) W ow ⟨RudolphCaps5Glue.zero,ov,center.symm⟩
  have hx : F (disk γ b z) = d t := by rw [ez,fp.1]
  have nz : z ≠ RudolphCaps5Glue.zero := by
    intro eq
    have tv : t = h (pointAt c) := by rw [← fd.1 t,← hx,eq,fc]
    rw [tv] at ht
    cases c <;> norm_num [pointAt,h0,h1,hi,zeroV,oneV,infV,strict] at ht
  have zv : z.val ≠ 0 := fun eq => nz (Subtype.ext eq)
  let g (u : ℂ) := atMark c (a*u^m)
  let f (u : ℂ) := (g u - v)⁻¹
  have ne : g z.val ≠ v := by
    intro eq
    apply miss t
    rw [← hx,law z nz hz]
    exact congrArg (fun r : ℂ => (r : R)) eq
  have deriv (x : ℂ) (xx : x ≠ 0) (yx : g x ≠ v) :
      ∃ u, HasDerivAt f u x ∧ u ≠ 0 := by
    obtain ⟨u,hu,nu⟩ := markDeriv c a ha m hm xx
    have nv := sub_ne_zero.mpr yx
    exact ⟨_,(hu.sub_const v).inv nv,div_ne_zero (neg_ne_zero.mpr nu) (pow_ne_zero _ nv)⟩
  obtain ⟨u,hd,nu⟩ := deriv z.val zv ne
  have df : ∀ᶠ x in 𝓝 z.val, DifferentiableAt ℂ f x := by
    have cg : ContinuousAt g z.val := (markDeriv c a ha m hm zv).choose_spec.1.continuousAt
    filter_upwards [continuousAt_id.eventually_ne zv,cg.eventually_ne ne] with x nxx nyx
    exact (deriv x nxx nyx).choose_spec.1.differentiableAt
  obtain ⟨q,nq,qeq⟩ := RudolphWeight9I.slope z f u hd nu df
  refine ⟨t,z,q,ht,hx,nq,?_⟩
  have hn : ∀ᶠ x in 𝓝 z, x ≠ RudolphCaps5Glue.zero := continuousAt_id.eventually_ne nz
  filter_upwards [qeq,op.mem_nhds hz,hn] with y eq hy ny
  rw [← hx,law y ny hy,law z nz hz]
  exact eq

end Frontier.RudolphWeight9J
end
