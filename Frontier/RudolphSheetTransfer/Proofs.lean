module

public import Frontier.RudolphSheetTransfer.Statements
public import Frontier.RudolphTwo.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphTransfer
open Frontier.RudolphSingular Frontier.RudolphTwo Frontier.RudolphCyclicRank
open scoped unitInterval
noncomputable section

open Multiplicative MulAction in
theorem factor : Factor_Stmt := by
  intro G _ _ p _ ex V nz st
  let W := Module.Dual (ZMod p) V
  let R (g : G) : Module.End (ZMod p) V :=
    { toFun := fun v => ⟨right p g v.val,st g v.val v.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have z (v : V) : R 0 v = v := Subtype.ext (funext fun i => congrArg v.val (add_zero i))
  have mul (g h : G) (v : V) : R g (R h v) = R (g+h) v :=
    Subtype.ext (funext fun i => congrArg v.val (add_assoc i g h))
  let _ : MulAction (Multiplicative G) W :=
    { smul := fun g f => f.comp (R (-g.toAdd))
      one_smul := by
        intro f
        apply LinearMap.ext
        intro v
        change f (R (-0) v) = f v
        rw [neg_zero,z]
      mul_smul := by
        intro g h f
        apply LinearMap.ext
        intro v
        change f (R (-(g.toAdd+h.toAdd)) v) = f (R (-h.toAdd) (R (-g.toAdd) v))
        rw [mul,neg_add_rev] }
  have hG : IsPGroup p (Multiplicative G) := by
    intro g
    exact ⟨1,by rw [pow_one]; exact (ofAdd_nsmul p g.toAdd).symm.trans (congrArg ofAdd (ex _))⟩
  have hW : IsPGroup p (Multiplicative W) := by
    intro w
    have ew : p • w.toAdd = 0 := by
      apply LinearMap.ext
      intro v
      change p • w.toAdd v = (0 : ZMod p)
      rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    exact ⟨1,by rw [pow_one]; exact (ofAdd_nsmul p w.toAdd).symm.trans (congrArg ofAdd ew)⟩
  let _ : Finite W := Finite.of_injective (fun f : W => ⇑f) DFunLike.coe_injective
  let _ : Finite (Multiplicative W) := Finite.of_equiv W ofAdd
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  let χ : W := (LinearMap.proj i).comp V.subtype
  have : Nontrivial W := ⟨χ,0,fun e => hi (DFunLike.congr_fun e ⟨v,hv⟩)⟩
  have dv : p ∣ Nat.card W := by
    rw [Nat.card_congr (ofAdd : W ≃ Multiplicative W)]
    exact hW.card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  have fix : (0 : W) ∈ fixedPoints (Multiplicative G) W := mem_fixedPoints.mpr fun _ => rfl
  obtain ⟨f,hf,ne'⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point W dv fix
  obtain ⟨u,hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact ne' (LinearMap.ext fun a => (h a).symm)
  obtain ⟨F,hF⟩ := f.exists_extend
  have e (x : V) : F x.val = f x := DFunLike.congr_fun hF x
  refine ⟨F,⟨(f u)⁻¹ • u.val,V.smul_mem _ u.property,by rw [map_smul,e,smul_eq_mul,inv_mul_cancel₀ hu]⟩,?_⟩
  intro g a ha
  let v : V := ⟨a,ha⟩
  have h := DFunLike.congr_fun (mem_fixedPoints.mp hf (ofAdd (-g))) v
  change f (R (- -g) v) = f v at h
  rw [neg_neg] at h
  exact (e (R g v)).trans (h.trans (e v).symm)

variable {X Y G D : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G]
    {q : C(Y,X)} {d : G → C(Y,Y)} (H : Sheets q d)
    [TopologicalSpace D] {a : D}

include H in
theorem lifts (K : (ContinuousMap.const D a).Homotopy (ContinuousMap.id D)) :
    ∃ s : C(D,X) → C(D,Y), (∀ u, q.comp (s u) = u) ∧
      ∀ u : C(D,Y), ∃! g, u = (d g).comp (s (q.comp u)) := by
  have h (f : C(D,X)) : ∃ y, q.comp y = f := by
    obtain ⟨z,hz⟩ := H.onto (f a)
    let B : C(I × D,X) := ⟨fun u => f (K u),by fun_prop⟩
    let r := ContinuousMap.const D z
    have start (b : D) : B (0,b) = q (r b) := by
      change f (K (0,b)) = q z
      rw [K.apply_zero]; exact hz.symm
    let F := H.cover.liftHomotopy B r start
    refine ⟨⟨fun b => F (1,b),by fun_prop⟩,ContinuousMap.ext fun b => ?_⟩
    have e : q (F (1,b)) = f (K (1,b)) :=
      congr_fun (H.cover.liftHomotopy_lifts B r start) (1,b)
    rw [K.apply_one] at e
    exact e
  choose s hs using h
  refine ⟨s,hs,fun u => ?_⟩
  let v := s (q.comp u)
  have e : q.comp v = q.comp u := hs _
  obtain ⟨g,hg,uniq⟩ := H.principal (v a) (u a) (DFunLike.congr_fun e a)
  refine ⟨g,ContinuousMap.ext fun y => ?_,fun l hl => uniq _ (DFunLike.congr_fun hl.symm a)⟩
  have ee : (fun t : I => u (K (t,y))) = fun t => d g (v (K (t,y))) :=
    H.cover.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun t => (DFunLike.congr_fun e (K (t,y))).symm.trans (H.over _ _).symm)
      0 (by rw [K.apply_zero]; exact hg.symm)
  have h' := congr_fun ee 1
  rw [K.apply_one] at h'
  exact h'

variable {p : ℕ} [Fact p.Prime]

def row (d : G → C(Y,Y)) (z : C(D,Y) → ZMod p) (u : C(D,Y)) (g : G) := z ((d g).comp u)

include H in
theorem base (V : Submodule (ZMod p) (G → ZMod p)) (f : (G → ZMod p) →ₗ[ZMod p] ZMod p)
    (fix : ∀ g, ∀ v ∈ V, f (right p g v) = f v)
    (z : Tri Y → ZMod p) (hz : Closed z) (inV : ∀ t, row d z t ∈ V) :
    ∃ w : Tri X → ZMod p, Closed w ∧ ∀ t, w (q.comp t) = f (row d z t) := by
  obtain ⟨s,_,hs⟩ := lifts H RudolphSmall.blow
  let w (t : Tri X) := f (row d z (s t))
  have e (t : Tri Y) : w (q.comp t) = f (row d z t) := by
    obtain ⟨g,hg,_⟩ := hs t
    refine (fix g _ (inV (s (q.comp t)))).symm.trans (congrArg f ?_)
    funext i
    change z ((d (i+g)).comp (s (q.comp t))) = z ((d i).comp t)
    apply congrArg z
    exact ContinuousMap.ext fun y =>
      (H.mul i g _).symm.trans (congrArg (d i) (DFunLike.congr_fun hg.symm y))
  refine ⟨w,?_,e⟩
  obtain ⟨r,hr,_⟩ := lifts H RudolphShiftHomology.expandTet
  intro x
  rw [← hr x]
  let y := r x
  change w (q.comp (f0 y)) - w (q.comp (f1 y)) + w (q.comp (f2 y)) - w (q.comp (f3 y)) = 0
  rw [e,e,e,e,← map_sub,← map_add,← map_sub]
  suffices row d z (f0 y) - row d z (f1 y) + row d z (f2 y) - row d z (f3 y) = 0 by
    rw [this,map_zero]
  exact funext fun i => hz ((d i).comp y)

include H in
theorem correction (V : Submodule (ZMod p) (G → ZMod p))
    (stable : ∀ g, ∀ v ∈ V, right p g v ∈ V)
    (f : (G → ZMod p) →ₗ[ZMod p] ZMod p) (one : ∃ v ∈ V, f v = 1)
    (fix : ∀ g, ∀ v ∈ V, f (right p g v) = f v) (b : Edge X → ZMod p) :
    ∃ a : Edge Y → ZMod p, ∀ u, row d (δ a) u ∈ V ∧ f (row d (δ a) u) = δ b (q.comp u) := by
  obtain ⟨s,_,hs⟩ := lifts H RudolphShiftHomology.expandI
  unfold ExistsUnique at hs
  choose g hg uniq using hs
  obtain ⟨v,hv,h1⟩ := one
  let a (t : Edge Y) := b (q.comp t) * v (g t)
  have e (t : Edge Y) : row d a t = b (q.comp t) • right p (g t) v := by
    funext i
    have hq : q.comp ((d i).comp t) = q.comp t := ContinuousMap.ext fun _ => H.over _ _
    have he : g ((d i).comp t) = i + g t := by
      apply Eq.symm
      apply uniq
      rw [hq]
      exact ContinuousMap.ext fun y =>
        (congrArg (d i) (DFunLike.congr_fun (hg t) y)).trans (H.mul i (g t) _)
    change b (q.comp ((d i).comp t)) * v (g ((d i).comp t)) = b (q.comp t) * v (i + g t)
    rw [hq,he]
  have mem (t : Edge Y) : row d a t ∈ V := by
    rw [e]
    exact V.smul_mem _ (stable _ _ hv)
  have read (t : Edge Y) : f (row d a t) = b (q.comp t) := by
    rw [e,map_smul,fix _ _ hv,h1,smul_eq_mul,mul_one]
  refine ⟨a,fun u => ?_⟩
  have eq : row d (δ a) u = row d a (e01 u) + row d a (e12 u) - row d a (e02 u) := rfl
  rw [eq,map_sub,map_add,read,read,read]
  exact ⟨V.sub_mem (V.add_mem (mem _) (mem _)) (mem _),rfl⟩

variable [Finite G]

include H in
theorem induction_bound (ex : ∀ g : G, p • g = 0)
    [Module.Finite (ZMod p) (H2 (ZMod p) X)] (V : Submodule (ZMod p) (G → ZMod p))
    (st : ∀ g, ∀ v ∈ V, right p g v ∈ V) :
    Bounded (fun z : Tri Y → ZMod p => Closed z ∧ ∀ t, row d z t ∈ V) := by
  classical
  induction V using WellFoundedLT.induction with
  | ind V ih =>
    by_cases bot : V = ⊥
    · refine ⟨{0},Set.finite_singleton _,fun z hz => ⟨0,rfl,0,funext fun t => ?_⟩⟩
      have eq := congr_fun ((V.eq_bot_iff.mp bot) _ (hz.2 t)) 0
      have id : (d 0).comp t = t := ContinuousMap.ext fun _ => H.zero _
      change z ((d 0).comp t) = 0 at eq
      simp [δ,id] at eq ⊢
      exact eq
    obtain ⟨f,one,fix⟩ := factor p ex V bot st
    let U := V ⊓ LinearMap.ker f
    have lt : U < V := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro h
      obtain ⟨v,hv,h1⟩ := one
      exact one_ne_zero (h1.symm.trans ((h hv).2 : f v = 0))
    have su : ∀ g, ∀ v ∈ U, right p g v ∈ U := fun g v hv =>
      ⟨st g v hv.1, (fix g _ hv.1).trans (show f v = 0 from hv.2)⟩
    obtain ⟨s,fs,small⟩ := ih U lt su
    let P := {z : Tri Y → ZMod p // Closed z ∧ ∀ t, row d z t ∈ V}
    choose w hw ew using fun z : P => base H V f fix z.val z.property.1 z.property.2
    let read (z : P) := toDual (w z) (hw z)
    let J := Set.range read
    let _ : Finite (Module.Dual (ZMod p) (H2 (ZMod p) X)) := Module.finite_of_finite (ZMod p)
    let lift (i : J) : P := i.property.choose
    have tag (i : J) : read (lift i) = i.val := i.property.choose_spec
    let S := Set.range (fun i : J => (lift i).val)
    refine ⟨(fun p => p.1 + p.2) '' (S ×ˢ s),
      ((Set.finite_range _).prod fs).image _,fun z hz => ?_⟩
    let t : P := ⟨z,hz⟩
    let i : J := ⟨read t,t,rfl⟩
    let u := lift i
    obtain ⟨b,hb⟩ := (same (hw t) (hw u)).mp (tag i).symm
    obtain ⟨a,ha⟩ := correction H V st f one fix b
    let y := z - u.val - δ a
    have m (r : Tri Y) : row d y r ∈ U := by
      change row d z r - row d u.val r - row d (δ a) r ∈ U
      refine ⟨V.sub_mem (V.sub_mem (hz.2 _) (u.property.2 _)) (ha r).1,?_⟩
      change f (row d z r - row d u.val r - row d (δ a) r) = 0
      rw [map_sub,map_sub,(ha r).2,← ew u r]
      change f (row d t.val r) - w u (q.comp r) - δ b (q.comp r) = 0
      rw [← ew t r,sub_eq_zero]
      exact congr_fun hb _
    obtain ⟨r,hr,c,hc⟩ := small y ⟨closed_sub (closed_sub hz.1 u.property.1) (d_closed _),m⟩
    refine ⟨u.val+r,⟨(u.val,r),⟨⟨i,rfl⟩,hr⟩,rfl⟩,a+c,?_⟩
    have he : δ (a+c) = δ a + δ c := by
      ext
      simp only [δ,Pi.add_apply]
      abel
    rw [he,← hc]
    unfold y
    abel

theorem transfer : Transfer_Stmt := by
  intro X Y G _ _ _ _ q d H p _ ex h
  apply (classes _ _).mp
  obtain ⟨s,fs,hs⟩ := induction_bound H ex ⊤ (fun _ _ _ => trivial)
  exact ⟨s,fs,fun z hz => hs z ⟨hz,fun _ => trivial⟩⟩

end
end Frontier.RudolphTransfer
