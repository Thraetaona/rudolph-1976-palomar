module

public import Frontier.RudolphCaps5Arcs.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Arcs
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {i : C(Y,X)} {a : C(Circle,X)} {p : ℕ}

theorem root (b : Fiber i a) : b.val ∈ piece i a b :=
  mem_pathComponentIn_self ⟨1,(show i b.val = a 1 from b.property).symm⟩

theorem sub {U : Part i a} : U.val ⊆ i ⁻¹' range a := by
  obtain ⟨_,b,rfl⟩ := U
  exact pathComponentIn_subset

theorem same {U V : Part i a} {x : Y} (u : x ∈ U.val) (w : x ∈ V.val) : U = V := by
  obtain ⟨_,b,rfl⟩ := U
  obtain ⟨_,c,rfl⟩ := V
  exact Subtype.ext ((pathComponentIn_congr u).symm.trans (pathComponentIn_congr w))

theorem onto : Function.Surjective cis := by
  intro z
  refine ⟨Complex.arg (z:ℂ) / (2*Real.pi),?_⟩
  change Circle.exp (_ / _ * _) = _
  rw [div_mul_cancel₀ _ (by positivity),Circle.exp_arg]

theorem neq (hp : 0 < p) (s : Bool) : winding p s ≠ 0 := by
  cases s <;> simp [winding,hp.ne']

theorem charts : Charts_Stmt := by
  intro X Y _ _ i a p step hp L
  constructor
  · intro y hy
    obtain ⟨b,hb⟩ := L.whole y hy
    exact ⟨⟨_,b,rfl⟩,(L.part b y).mpr hb⟩
  intro side U
  obtain ⟨_,b,rfl⟩ := U
  let g : C(ℝ,Y) := ⟨fun t => L.walk b (winding p side*t),by fun_prop⟩
  have same (t u : ℝ) : g t = g u ↔ cis t = cis u := by
    change L.walk b _ = L.walk b _ ↔ _
    rw [L.period,← div_eq_one,← cis_sub,integer,← mul_sub]
    have hf : (p : ℝ) ≠ 0 := by positivity
    cases side
    · simp only [winding,Bool.false_eq_true,↓reduceIte,neg_mul,neg_div,mul_div_cancel_left₀ _ hf]
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨-k,by rw [Int.cast_neg,hk,neg_neg]⟩
      rintro ⟨k,hk⟩
      exact ⟨-k,by rw [Int.cast_neg,hk]⟩
    · simp only [winding,↓reduceIte,mul_div_cancel_left₀ _ hf,mem_range,eq_comm]
  have qc : IsQuotientMap cis := by
    refine IsOpenMap.isQuotientMap ?_ cis.continuous onto
    exact Circle.isCoveringMap_exp.isOpenMap.comp
      (Homeomorph.mulRight₀ (2 * Real.pi) (by positivity)).isOpenMap
  have fac : Function.FactorsThrough g cis := fun _ _ h => (same _ _).mpr h
  let f := qc.lift g fac
  have law (t : ℝ) : f (cis t) = g t := DFunLike.congr_fun (qc.lift_comp g fac) t
  refine ⟨f,?_,?_,?_⟩
  · intro z w
    obtain ⟨t,rfl⟩ := onto z
    obtain ⟨u,rfl⟩ := onto w
    rw [law,law]
    exact (same t u).mp
  · ext y
    change y ∈ range f ↔ JoinedIn _ b.val y
    rw [L.part]
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨t,rfl⟩ := onto z
      exact ⟨_,(law t).symm⟩
    rintro ⟨t,rfl⟩
    refine ⟨cis (t / winding p side),?_⟩
    rw [law]
    change L.walk b _ = _
    rw [mul_div_cancel₀ _ (neq hp side)]
  intro t
  rw [law]
  exact L.proj b _

theorem fixedTurn {step : Fiber i a → Fiber i a} {v : Y ≃ₜ Y}
    (cov : IsCoveringMap i) (inj : Function.Injective a) (L : Circles i a p step)
    (b : Fiber i a) (θ : ℝ) (side : Bool)
    (law : ∀ t, v (L.walk b t) = L.walk b (t+p*(if side then θ else -θ)))
    {U : Part i a} (eq : U.val = piece i a b) {g : C(Circle,Y)} (par : Param p side U g)
    (z : Circle) : v (g z) = g (cis θ * z) := by
  have m : g (cis 0) ∈ piece i a b := by rw [← eq,← par.2.1]; exact mem_range_self _
  obtain ⟨d,hd⟩ := (L.part _ _).mp m
  have zero : cis d = 1 := by
    apply inj
    rw [← L.proj b,hd,par.2.2,mul_zero,cis_zero]
  have e (t) : g (cis t) = L.walk b (d+winding p side*t) := by
    refine congrFun (cov.eq_of_comp_eq (g.continuous.comp cis.continuous)
      (show Continuous (fun u => L.walk b (d+winding p side*u)) from by fun_prop) ?_ 0 ?_) t
    · funext u
      change i (g (cis u)) = i (L.walk b _)
      rw [par.2.2,L.proj,cis_add,zero,one_mul]
    simpa using hd.symm
  obtain ⟨t,rfl⟩ := onto z
  rw [← cis_add,e,e,law]
  congr 1
  cases side <;> simp only [winding,Bool.false_eq_true,↓reduceIte] <;> ring

theorem hits : Hits_Stmt := by
  intro X Y E Q _ _ _ _ p s prime _ T i a v O θ side cov inj maps real
  obtain ⟨step,L,u,ontoU,eq,sh,_,h⟩ := real
  choose b key walk using h
  let r (x : CentersOf O) : Part i a := ⟨piece i a (b x),b x,rfl⟩
  have ok (x) : Hit v (r x) := by
    refine ⟨(b x).val,root _,?_⟩
    exact ((sh _ _).mp (by rw [key]; exact x.property)).symm
  let f (x) : {U : Part i a // Hit v U} := ⟨r x,ok x⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      rw [← key,← key,eq]
      have a0 : r x = r y := congrArg Subtype.val he
      change (b y).val ∈ (r x).val
      rw [a0]
      exact root _
    rintro ⟨⟨_,c,rfl⟩,y,hy,hv⟩
    change JoinedIn (i ⁻¹' range a) c.val y at hy
    change JoinedIn (i ⁻¹' range a) c.val (v y) at hv
    have mo := (hy.map v.continuous.continuousOn).mono maps.image_subset
    let x : CentersOf O := ⟨u c,(sh _ _).mpr (mo.trans hv.symm)⟩
    refine ⟨x,Subtype.ext (Subtype.ext ?_)⟩
    exact (pathComponentIn_congr ((eq (b x) c).mp (key x))).symm
  exact ⟨Equiv.ofBijective f bij,fun x _ hg => fixedTurn cov inj L (b x) (θ x) side (walk x) rfl hg⟩

end
end Frontier.RudolphCaps5Arcs
