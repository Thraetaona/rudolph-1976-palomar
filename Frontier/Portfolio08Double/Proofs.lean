module

public import Frontier.Portfolio08Double.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
namespace Frontier.Portfolio08Double
open Canon Finsupp Frontier.Portfolio07Link Frontier.Portfolio08Simplex Frontier.Portfolio08Kernel

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : C(Y,X)} {s : C(Y,Y)}
  {n : ℕ}

namespace DeckChain

abbrev P (q : C(Y,X)) (n : ℕ) := pushTwisted ℤ q n

lemma natural (q : C(Y,X)) (c : Cn Y (n+1)) :
    P q n ((D Y).boundary n c) = (D X).boundary n (P q (n+1) c) :=
  chainBoundary_pushTwisted q c

lemma lifts (h : Double p s) (a : SingularSimplex X n) :
    ∃ v : SingularSimplex Y n, p.comp v = a := by
  obtain ⟨y,hy⟩ := h.onto (a (simplexVertex 0))
  obtain ⟨v,⟨_,hv⟩,_⟩ := h.cover.existsUnique_continuousMap_lifts a _ y hy
  exact ⟨v,ContinuousMap.ext (congrFun hv)⟩

lemma fibers (h : Double p s) (a b : SingularSimplex Y n) (he : p.comp a = p.comp b) :
    b = a ∨ b = s.comp a := by
  let t : ClosedSimplex n := simplexVertex 0
  have hg : p ∘ b = p ∘ a := congrArg DFunLike.coe he.symm
  rcases h.fiber (a t) (b t) (congrFun hg t).symm with ht | ht
  · exact .inl (ContinuousMap.ext (congrFun
      (h.cover.eq_of_comp_eq b.continuous a.continuous hg t ht)))
  · have h' : p ∘ b = p ∘ (s.comp a) := funext fun x => (congrFun hg x).trans (h.proj _).symm
    exact .inr (ContinuousMap.ext (congrFun
      (h.cover.eq_of_comp_eq b.continuous (s.comp a).continuous h' t ht)))

lemma square (h : Double p s) (c : Cn Y n) : P s n (P s n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,hu,hv]
  | single a i =>
    rw [pushTwisted_single,pushTwisted_single,show s.comp (s.comp a) = a from
      ContinuousMap.ext fun x => h.invol _]

lemma project (h : Double p s) (c : Cn Y n) : P p n (P s n c) = P p n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | single a i =>
    rw [pushTwisted_single,pushTwisted_single,pushTwisted_single,
      show p.comp (s.comp a) = p.comp a from ContinuousMap.ext fun x => h.proj _]

lemma onto (h : Double p s) (c : Cn X n) : ∃ b, P p n b = c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add u v hu hv =>
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hv
    exact ⟨a+b,map_add _ _ _⟩
  | single a i =>
    obtain ⟨v,hv⟩ := lifts h a
    exact ⟨single v i,by rw [pushTwisted_single,hv]⟩

lemma diff (h : Double p s) (c : Cn Y n) (hc : P p n c = 0) :
    ∃ b, c = b - P s n b := by
  choose v hv using lifts (n := n) h
  let L : Cn X n →ₗ[ℤ] Cn Y n := linearCombination ℤ (fun a => single (v a) 1)
  suffices ∃ b, c - L (P p n c) = b - P s n b by rwa [hc,map_zero,sub_zero] at this
  clear hc
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add u w hu hw =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hw
    exact ⟨a+b,by rw [map_add,map_add,add_sub_add_comm,ha,hb,map_add,add_sub_add_comm]⟩
  | single a i =>
    have he : L (P p n (single a i)) = single (v (p.comp a)) i := by
      unfold L; rw [pushTwisted_single,linearCombination_single,smul_single,smul_eq_mul,mul_one]
    rw [he]
    rcases fibers h a (v (p.comp a)) (hv _).symm with e | e
    · exact ⟨0,by rw [e,sub_self,map_zero,sub_zero]⟩
    · exact ⟨single a i,by rw [e,pushTwisted_single]⟩

lemma anti (h : Double p s) (c : Cn Y n) (hc : P p n c = 0) :
    P s n c = -c := by
  obtain ⟨b,rfl⟩ := diff h c hc
  rw [map_sub,square h,neg_sub]

/-- Extract the coefficient on one chosen lift over each simplex. -/
lemma evenProjection (h : Double p s) (c : Cn Y n) (hc : P s n c = c) :
    ∃ z, P p n c = (2:ℤ) • z := by
  classical
  choose v hv using lifts (n := n) h
  let A : Cn Y n →ₗ[ℤ] Cn X n :=
    linearCombination ℤ (fun a => if v (p.comp a) = a then single (p.comp a) 1 else 0)
  refine ⟨A c,?_⟩
  suffices P p n c = A c + A (P s n c) by rw [this,hc,two_smul]
  clear hc
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => rw [map_add,map_add,map_add,map_add,hu,hw,add_add_add_comm]
  | single a i =>
    have hf : s.comp a ≠ a := fun ha => h.free (a (simplexVertex 0))
      (DFunLike.congr_fun ha (simplexVertex 0))
    have hp : p.comp (s.comp a) = p.comp a := ContinuousMap.ext fun x => h.proj _
    unfold A; rw [pushTwisted_single,pushTwisted_single,linearCombination_single,
      linearCombination_single,hp]
    rcases fibers h a (v (p.comp a)) (hv _).symm with e | e
    · rw [e,ite_eq_left rfl,ite_eq_right (Ne.symm hf),smul_zero,add_zero,smul_single,smul_eq_mul,mul_one]
    · rw [e,ite_eq_right hf,ite_eq_left rfl,smul_zero,zero_add,smul_single,smul_eq_mul,mul_one]

lemma cancel (h : Double p s) (c : Cn Y n) (hc : P s n c = c)
    (hp : P p n c = 0) : c = 0 := by
  have e : (2:ℤ) • c = 0 := by rw [two_smul,← sub_neg_eq_add,← anti h c hp,hc,sub_self]
  exact (smul_eq_zero.mp e).resolve_left (by decide)

end DeckChain
open DeckChain

/-- The kernel of projection on cycles is still generated by deck differences
of cycles. The possible obstruction is a two-torsion class downstairs. -/
private lemma correct (h : Double p s) (hb : Base X)
    (c : Cn Y 2) (hc : (D Y).boundary 1 c = 0) (hp : P p 2 c = 0) :
    ∃ z : Cn Y 2, (D Y).boundary 1 z = 0 ∧ c = z - P s 2 z := by
  obtain ⟨b,rfl⟩ := diff h c hp
  rw [map_sub,← natural,sub_eq_zero] at hc
  obtain ⟨d,hd⟩ := evenProjection h _ hc.symm
  obtain ⟨x,hx⟩ := hb.2 d 2 (by decide) ⟨P p 2 b,(natural p b).symm.trans hd⟩
  obtain ⟨y,rfl⟩ := onto h x
  let z := b - (y + P s 2 y)
  have eq : b - P s 2 b = z - P s 2 z := by
    unfold z
    rw [map_sub,map_add,square h]; abel
  refine ⟨z,cancel h _ ?_ ?_,eq⟩
  · apply Eq.symm
    rw [← sub_eq_zero, natural, ← map_sub,← eq,map_sub,← natural,← hc,sub_self]
  · unfold z
    rw [map_sub,map_add,map_sub,map_add,hd,← natural s,project h,natural p,hx,two_smul,sub_self]

private lemma antiClass (h : Double p s) (hb : Base X) (c : Cn Y 2)
    (hc : (D Y).boundary 1 c = 0) :
    ∃ w, c + P s 2 c = (D Y).boundary 2 w := by
  obtain ⟨w,hw⟩ := hb.1 (P p 2 c) (by rw [← natural,hc,map_zero])
  obtain ⟨v,rfl⟩ := onto h w
  have e := anti h (c - (D Y).boundary 2 v) (by rw [map_sub,natural,hw,sub_self])
  rw [map_sub,natural] at e
  refine ⟨v + P s 3 v,?_⟩
  rw [map_add]
  have e' := sub_eq_iff_eq_add.mp e
  rw [e']; abel

theorem halves : Halves_Stmt := by
  intro X Y _ _ p s h hb c hc
  obtain ⟨w,hw⟩ := hb.1 (P p 2 c) (by rw [← natural,hc,map_zero])
  obtain ⟨v,rfl⟩ := onto h w
  obtain ⟨z,hz,he⟩ := correct h hb (c - (D Y).boundary 2 v)
    (by rw [map_sub,hc,EdgeTwist.boundary_boundary,sub_self]) (by rw [map_sub,natural,hw,sub_self])
  obtain ⟨x,hx⟩ := antiClass h hb z hz
  refine ⟨z,hz,v-x,?_⟩
  rw [map_sub,← hx,sub_eq_iff_eq_add.mp he,two_smul]
  abel

/-- Nakayama's determinant argument produces one odd integer for every cycle. -/
private lemma uniform [CompactSpace Y] [T2Space Y] (d : ℕ) [NeZero d]
    (hY : IsTopologicalManifoldWithBoundary d Y) (h : Halves Y) :
    ∃ r : ℤ, Odd r ∧ ∀ c : Cn Y 2, (D Y).boundary 1 c = 0 →
      ∃ w, (D Y).boundary 2 w = r • c := by
  let H := (D Y).Homology Set.univ 2
  have : Module.Finite ℤ H := Portfolio07Orientation.finiteTwist Y d hY ℤ (D Y) 2
  let J : Ideal ℤ := Ideal.span {2}
  let T : Submodule ℤ H := ⊤
  let Z := relCycles (D Y).boundary (twistedWithin ℤ Set.univ) (fun _ => ⊥) 2
  let f : Z →ₗ[ℤ] H := relClass (D Y).boundary (twistedWithin ℤ Set.univ) (fun _ => ⊥) 2
  have sur : Function.Surjective f := relClass_surjective
  have le : T ≤ J • T := by
    intro a _
    obtain ⟨c,rfl⟩ := sur a
    obtain ⟨z,hz,w,hw⟩ := h c.val c.prop.2
    let y : Z := ⟨z,⟨by rw [twistedWithin_univ]; trivial,hz⟩⟩
    have eq : f c = (2:ℤ) • f y := by
      rw [← map_smul,← sub_eq_zero,← map_sub]
      apply relClass_eq_zero.mpr
      refine ⟨w,by rw [twistedWithin_univ]; trivial,?_⟩
      change c.val - (2:ℤ) • z - (D Y).boundary 2 w = 0
      rw [hw]; abel
    rw [eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J T
    Module.Finite.fg_top le
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp hr
  refine ⟨r,⟨k,by omega⟩,?_⟩
  intro c hc
  let y : Z := ⟨c,⟨by rw [twistedWithin_univ]; trivial,hc⟩⟩
  have h0 := hr' (f y) Submodule.mem_top
  rw [← map_smul] at h0
  obtain ⟨w,_,hw⟩ := relClass_eq_zero.mp h0
  exact ⟨w,(sub_eq_zero.mp hw).symm⟩

private lemma vanish {r : ℤ} (hr : Odd r)
    (kill : ∀ c : Cn Y 2, (D Y).boundary 1 c = 0 →
      ∃ w, (D Y).boundary 2 w = r • c) : Middle Y := by
  have hr0 : r ≠ 0 := fun e => Int.not_odd_zero (e ▸ hr)
  have h (x : singularHomology 2 Y) : r • x = 0 := by
    obtain ⟨a,rfl⟩ := cycleClass_surjective x
    have hc : (D Y).boundary 1 (scalarChain ℤ 2 a.val) = 0 := by
      rw [boundary_scalarChain,show singularBoundary Y 1 a.val = 0 from a.prop,map_zero]
    obtain ⟨w,hw⟩ := kill _ hc
    rw [← map_zsmul,cycleClass_eq_zero_iff]
    refine ⟨ofTwistedInt 3 w,?_⟩
    rw [singularBoundary_ofTwistedInt,hw,map_zsmul,ofTwistedInt_scalarChain]
    rfl
  have hzero (x : singularHomology 2 Y) : rationalHomology 1 x = 0 := by
    have eq := congrArg (rationalHomology 1) (h x)
    rw [map_zsmul,map_zero,← Int.cast_smul_eq_zsmul ℚ] at eq
    exact (smul_eq_zero.mp eq).resolve_left (Int.cast_ne_zero.mpr hr0)
  have hs : Submodule.span ℚ (Set.range (rationalHomology (X := Y) 1)) ≤ ⊥ :=
    Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact hzero x)
  rw [span_range_rationalHomology] at hs
  exact ⟨fun x y => sub_eq_zero.mp (hs (show x-y ∈ ⊤ from Submodule.mem_top))⟩

theorem middle : Middle_Stmt := by
  intro Y _ _ _ d _ hY h
  obtain ⟨r,hr,hk⟩ := uniform d hY h
  exact ⟨⟨r,hr,hk⟩,vanish hr hk⟩

end Frontier.Portfolio08Double
