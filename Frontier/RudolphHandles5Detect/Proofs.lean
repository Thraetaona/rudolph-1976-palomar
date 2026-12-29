module

public import Frontier.RudolphHandles5Detect.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphHandles5Detect

open Finsupp Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5
open Frontier.RudolphPair5 Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups
  Frontier.RudolphTowers

open Set Topology

lemma coefficient {μ g : TwistedChains X k 3} {x : X} (hg : IsLocalGenerator ∅ x g)
    {n : k} (e : IsRelNull ∅ {x} (μ - n • g)) : IsRelNull ∅ {x} μ ↔ n = 0 := by
  constructor
  · intro h
    apply hg.eq_zero
    simpa using h.sub e
  rintro rfl
  simpa using e

lemma localConst [T2Space X] (M : Thick X) {μ : TwistedChains X k 3}
    (h : chainBoundary X k 2 μ = 0) (x : X) :
    ∀ᶠ y in 𝓝 x, IsRelNull ∅ {x} μ ↔ IsRelNull ∅ {y} μ := by
  obtain ⟨N,hn,g,_,gen⟩ := M.1.exists_nhds_isLocalGenerator x
  have ge := fun y hy => M.1.mapCoeffs_isLocalGenerator (R := k) (gen y hy)
  rw [M.2] at ge
  have hg := ge x (mem_of_mem_nhds hn)
  obtain ⟨n,e⟩ := hg.exists_smul μ (cycle h _)
  obtain ⟨U,op,hx,he⟩ := e.exists_isOpen
  filter_upwards [hn,op.mem_nhds (singleton_subset_iff.mp hx)] with y hy yu
  exact (coefficient hg e).trans (coefficient (ge y hy) (he.mono (singleton_subset_iff.mpr yu))).symm


lemma genAt [T2Space X] [PathConnectedSpace X] (M : Thick X)
    {μ : TwistedChains X k 3} (h : chainBoundary X k 2 μ = 0)
    (x : X) (nx : ¬ IsRelNull ∅ {x} μ) (y : X) : IsLocalGenerator ∅ y μ := by
  obtain ⟨N,hn,g,_,gen⟩ := M.1.exists_nhds_isLocalGenerator y
  have hg := M.1.mapCoeffs_isLocalGenerator (R := k) (gen y (mem_of_mem_nhds hn))
  rw [M.2] at hg
  obtain ⟨n,e⟩ := hg.exists_smul μ (RudolphLocal5.cycle h _)
  have nz : n ≠ 0 := by
    apply mt (coefficient hg e).mpr
    obtain ⟨p⟩ := PathConnectedSpace.joined x y
    have eq := (isPreconnected_range p.continuous).induction₂
      (fun u v => IsRelNull ∅ {u} μ ↔ IsRelNull ∅ {v} μ)
      (fun a _ => (localConst M h a).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ ab bc => ab.trans bc) (fun _ _ _ _ ab => ab.symm)
      (show x ∈ range p from ⟨0,p.source⟩) (show y ∈ range p from ⟨1,p.target⟩)
    exact mt eq.mpr nx
  have gg : IsLocalGenerator ∅ y (n • mapCoeffs (Int.castRingHom k) 3 g) := by
    refine ⟨?_,?_,?_⟩
    · rw [IsRelCycle,map_smul]
      exact Submodule.smul_mem _ _ hg.isRelCycle
    · intro c hc
      obtain ⟨a,ha⟩ := hg.exists_smul c hc
      exact ⟨a / n,by rw [smul_smul,div_mul_cancel₀ a nz];exact ha⟩
    intro a ha
    rw [smul_smul] at ha
    exact (mul_eq_zero.mp (hg.eq_zero _ ha)).resolve_right nz
  exact gg.of_isRelNull_sub (by simpa using e.smul (-1))

lemma fieldPair [T2Space X] [CompactSpace X] {c : Coordinates}
    (mc : Matches c) (M : Thick X) (y : C₃ X) (hy : boundary3 y = 0)
    (localgen : ∀ x, IsLocalGenerator ∅ x (mapCoeffs (Int.castRingHom k) 3 (encode c.three y)))
    (z : closed k X) (hz : ∀ b, (∀ d, delta b d = 0) → lift (back b z.val) y = 0) :
    z ∈ exacts k X := by
  let μ := mapCoeffs (Int.castRingHom k) 3 (encode c.three y)
  let θ := EdgeTwist.trivial X k
  have d : θ.boundary 2 μ = 0 := by
    change chainBoundary X k 2 _ = _
    unfold μ
    rw [← mapCoeffs_chainBoundary,sync mc,hy,map_zero,map_zero]
  have rel : θ.boundary 2 μ ∈ twistedWithin k (manifoldBoundary 3 X) 2 := d ▸ zero_mem _
  have ac := (θ.comap (subtypeInclusion Set.univ)).capTheory_isAcyclicOn_univ_of_isLocalGenerator
    M.1 isOpen_univ rel (fun x _ => by rw [M.2];exact localgen x)
  apply exact_of_all mc
  intro v hv
  have mem : θ.boundary 0 v ∈ twistedWithin k (manifoldBoundary 3 X) 0 := by
    rw [show θ.boundary 0 v = 0 from hv];exact zero_mem _
  obtain ⟨φ,p,b,hb⟩ := θ.exists_twistedCap_sub_boundary_mem rel ac
    (show 2 + (0 + 1) = 2 + 1 from rfl) mem
  rw [M.2,twistedWithin_empty,Submodule.mem_bot,sub_eq_zero] at hb
  let f := fun d : Tri X => φ (simplex c.two d)
  have h (a : SingularSimplex X 2) : f (r2 c a) = φ a := by
    unfold f r2
    rw [simple]
  have df (t : Tet X) : delta f t = 0 := by
    let a := simplex c.three t
    have he := congrFun p a
    unfold θ at he
    rw [EdgeTwist.trivial_inv,EdgeTwist.coboundary_apply,Fin.sum_univ_four] at he
    norm_num [trivial_height] at he
    obtain ⟨i,j,l,m⟩ := mc.tri a
    rw [← show r3 c a = t from read3 c t,delta,← i,← j,← l,← m,h,h,h,h]
    simpa only [sub_eq_add_neg] using he
  have ev : readEdge c z (θ.cap (show 2 + 1 = 3 from rfl) φ μ) = 0 := by
    rw [readEdge,linearCombination_cap_trivial]
    have e : (fun a : SingularSimplex X 3 => φ (a.face 3) * z.val (r1 c (a.edge 2 3))) =
        fun a => back f z.val (r3 c a) := by
      funext a
      rw [back,last mc,← (mc.tri a).2.2.2,h]
    rw [e]
    exact (eval3 c _ y).trans (hz f df)
  have u := congrArg (readEdge c z) hb
  rw [map_sub,ev,read_null mc,zero_sub,neg_eq_zero] at u
  exact u


theorem page : RudolphHandles5Detect.Page_Stmt := by
  rintro X k _ _ _ _ _ M a ha ⟨w,z,ne⟩ t ht
  obtain ⟨c,mc⟩ := coordinates
  let μ := mapCoeffs (Int.castRingHom k) 3 (sweep c a)
  have h : chainBoundary _ k 2 μ = 0 := by
    unfold μ
    rw [← mapCoeffs_chainBoundary,sweeps mc a ha,map_zero]
  have exists_nonzero : ∃ x, ¬ IsRelNull ∅ {x} μ := by
    by_contra! all
    obtain ⟨v,hv⟩ := isRelNull_of_forall_singleton isCompact_univ (RudolphLocal5.cycle h _)
      (fun x _ => all x)
      (fun K hk _ => by rw [← M.2]; exact M.1.isRelAcyclicAbove_compact hk le_rfl)
    rw [awayChains,compl_univ,twistedWithin_empty,sup_bot_eq,Submodule.mem_bot,sub_eq_zero] at hv
    obtain ⟨b,hb,e⟩ := RudolphPrism5.detect w z
    let q := pre k (project X) z
    have dg : differential (back b q.val) = 0 := by
      rw [RudolphDual4Cap.right b q.val hb]
      funext r
      rw [RudolphDual4Cap.product,RudolphStokes.dg,q.property _,sub_self,mul_zero];rfl
    apply ne
    rw [← e,← eval3 c]
    unfold μ sweep at hv
    rw [hv]
    exact RudolphCross5.test mc _ dg _
  obtain ⟨x,nx⟩ := exists_nonzero
  obtain ⟨u,hu⟩ := fieldPair mc M (prism₂ (spin X) a) (by rw [prismLaw₂,sub_self,ha,map_zero,sub_self])
    (genAt M h x nx) (pre k (project X) t)
    (fun f hf => by
      obtain ⟨l,_,e⟩ := slant f hf
      exact (e t a).trans (ht l))
  exact ⟨fun x => u (x,1),fun e => hu ((RudolphPrism5.insert X).comp e)⟩

theorem detect : RudolphHandles5Detect.Detect_Stmt := by
  rintro N D X k _ _ _ _ _ P M rel ⟨u,v,nz⟩
  obtain ⟨c,hc,e⟩ := RudolphHandleCups.cycle P rel
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have ne : cup w z c ≠ 0 := (e w z).symm ▸ nz
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective _ t
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply page M c hc ⟨w,z,ne⟩ r
  intro l
  rw [e,ht]
  simp [formAt]

end Frontier.RudolphHandles5Detect
end
