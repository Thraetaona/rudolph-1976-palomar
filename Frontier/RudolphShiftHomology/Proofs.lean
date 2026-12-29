module

public import Frontier.RudolphShiftHomology.Statements
public import Frontier.RudolphSmall.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphShiftHomology
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSpace FreeAddCommGroup
open scoped unitInterval
noncomputable section

section
variable {A : Type}

private def signedSum (g : ℤ → C₀ A) : ℤ → C₀ A
  | .ofNat n => ∑ k ∈ Finset.range n, g ↑k
  | .negSucc n => -(∑ k ∈ Finset.range (n+1), g (.negSucc k))

private theorem successor (g : ℤ → C₀ A) (n : ℤ) :
    signedSum g (n+1) - signedSum g n = g n := by
  cases n with
  | ofNat n =>
    change signedSum g (.ofNat (n+1)) - signedSum g (.ofNat n) = _
    rw [signedSum,signedSum,Finset.sum_range_succ,add_sub_cancel_left]
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change signedSum g (.ofNat 0) - signedSum g (.negSucc 0) = _
      simp [signedSum]
    | succ n =>
      change signedSum g (.negSucc n) - signedSum g (.negSucc (n+1)) = _
      rw [signedSum,signedSum,Finset.sum_range_succ (fun k => g (.negSucc k)) (n+1)]
      abel

/-- The chain-level finite difference has no kernel. A signed discrete
antiderivative on each orbit gives a left inverse, including negative sheets. -/
theorem differenceFree (step : A → A) (g : ℤ → A → A) (k : A → ℤ)
    (h₀ : ∀ x, g 0 x = x) (h₁ : ∀ n x, g n (step x) = g (n+1) x)
    (hk : ∀ x, k (step x) = k x + 1) (v : C₀ A)
    (h : FreeAddCommGroup.map step v - v = 0) : v = 0 := by
  let G (x : A) (n : ℤ) := of (g (n-k x) x)
  have same (x : A) : G (step x) = G x := by
    funext n
    dsimp [G]
    rw [h₁,hk,show n - (k x+1) + 1 = n - k x by abel]
  let P : C₀ A →+ C₀ A := lift fun x => signedSum (G x) (k x)
  have id : P.comp (FreeAddCommGroup.map step - AddMonoidHom.id _) = AddMonoidHom.id _ := by
    apply lift_ext
    intro x
    change P (of (step x) - of x) = of x
    rw [map_sub]
    simp only [P,lift_apply_of,same,hk,successor]
    change of (g (k x-k x) x) = _
    rw [sub_self,h₀]
  have e := DFunLike.congr_fun id v
  change P (FreeAddCommGroup.map step v - v) = v at e
  rw [h,map_zero] at e
  exact e.symm

end

variable {X : Type} [TopologicalSpace X] {x : X} {deg : Travel x →+ ℤ}
  {Z : FiberBundleCore X X ℤ} (R : Regular deg Z)

def project (Z : FiberBundleCore X X ℤ) : C(Z.TotalSpace,X) := ⟨Z.proj,Z.continuous_proj⟩
def translate (R : Regular deg Z) (n : ℤ) : C(Z.TotalSpace,Z.TotalSpace) :=
  ⟨deck Z n,R.acts _⟩

theorem atZero (y : Z.TotalSpace) : translate R 0 y = y := by
  rcases y with ⟨a,n⟩
  change ℤ at n
  exact congrArg (fun i : ℤ => (⟨a,i⟩ : Z.TotalSpace)) (zero_add n)

theorem after (n : ℤ) (y : Z.TotalSpace) :
    translate R n (translation R y) = translate R (n+1) y := by
  rcases y with ⟨a,k⟩
  change ℤ at k
  exact congrArg (fun i : ℤ => (⟨a,i⟩ : Z.TotalSpace)) (add_assoc n 1 k).symm

theorem before (n : ℤ) (y : Z.TotalSpace) :
    translate R (n+1) y = translation R (translate R n y) := by
  rcases y with ⟨a,k⟩
  change ℤ at k
  exact congrArg (fun i : ℤ => (⟨a,i⟩ : Z.TotalSpace)) (show n+1+k = 1+(n+k) by abel)

def sheet (Z : FiberBundleCore X X ℤ) (y : Z.TotalSpace) : ℤ := y.snd

theorem sheetStep (y : Z.TotalSpace) : sheet Z (translation R y) = sheet Z y + 1 :=
  add_comm 1 (sheet Z y)

theorem free₀ (c : C₀ Z.TotalSpace) (h : push₀ (translation R) c - c = 0) : c = 0 :=
  differenceFree (translation R) (fun n => translate R n) (sheet Z)
    (atZero R) (after R) (sheetStep R) c h

theorem free₁ (c : C₁ Z.TotalSpace) (h : push₁ (translation R) c - c = 0) : c = 0 :=
  differenceFree (fun e : Edge Z.TotalSpace => (translation R).comp e)
    (fun n e => (translate R n).comp e) (fun e => sheet Z (e 0))
    (fun e => ContinuousMap.ext fun u => atZero R (e u))
    (fun n e => ContinuousMap.ext fun u => after R n (e u))
    (fun e => sheetStep R (e 0)) c h

variable {D : Type} [TopologicalSpace D] {a : D}
  (K : (ContinuousMap.const D a).Homotopy (ContinuousMap.id D))

include K R in
theorem liftSimplex (f : C(D,X)) :
    ∃ y : C(D,Z.TotalSpace), (project Z).comp y = f := by
  let H : C(I × D,X) := ⟨fun z => f (K z),by fun_prop⟩
  let s := ContinuousMap.const D (⟨f a,(0:ℤ)⟩ : Z.TotalSpace)
  have start (b : D) : H (0,b) = Z.proj (s b) := by
    change f (K (0,b)) = f a
    rw [K.apply_zero]; rfl
  let F := R.cover.liftHomotopy H s start
  refine ⟨⟨fun b => F (1,b),by fun_prop⟩,ContinuousMap.ext fun b => ?_⟩
  have e : Z.proj (F (1,b)) = f (K (1,b)) :=
    congr_fun (R.cover.liftHomotopy_lifts H s start) (1,b)
  rw [K.apply_one] at e
  exact e

include K R in
theorem kernel (c : FreeAddCommGroup C(D,Z.TotalSpace))
    (hc : FreeAddCommGroup.map (fun u => (project Z).comp u) c = 0) :
    ∃ v, FreeAddCommGroup.map (fun u : C(D,Z.TotalSpace) => (translation R).comp u) v - v = c := by
  apply orbitKernel (fun y : C(D,Z.TotalSpace) => (project Z).comp y)
    (fun y => (translation R).comp y) (fun y n => (translate R n).comp y)
    (fun y => ContinuousMap.ext fun u => atZero R (y u))
    (fun y n => ContinuousMap.ext fun u => before R n (y u))
    (liftSimplex R K) _ c hc
  intro y z h
  obtain ⟨n,hn,_⟩ := R.principal (z a) (y a) (DFunLike.congr_fun h.symm a)
  refine ⟨n,ContinuousMap.ext fun b => ?_⟩
  let g : I → Z.TotalSpace := fun t => y (K (t,b))
  let f : I → Z.TotalSpace := fun t => translate R n (z (K (t,b)))
  have e : g = f := R.cover.eq_of_comp_eq (by unfold g; fun_prop) (by unfold f; fun_prop)
    (funext fun t => DFunLike.congr_fun h (K (t,b))) 0 (by
      unfold f g
      rw [K.apply_zero]
      exact hn.symm)
  have he := congr_fun e 1
  unfold f g at he
  rw [K.apply_one] at he
  exact he

def expandI : (ContinuousMap.const I (0:I)).Homotopy (ContinuousMap.id I) where
  toFun z := z.1 * z.2
  continuous_toFun := by fun_prop
  map_zero_left := by simp
  map_one_left := by simp

def expandTet : (ContinuousMap.const Δ3 (⟨(0,0,0),le_rfl,le_rfl⟩:Δ3)).Homotopy
    (ContinuousMap.id Δ3) where
  toFun z := ⟨(z.1*z.2.val.1,z.1*z.2.val.2.1,z.1*z.2.val.2.2),
    show (z.1:ℝ) * z.2.val.2.2 ≤ (z.1:ℝ) * z.2.val.2.1 from
      mul_le_mul_of_nonneg_left z.2.property.1 z.1.property.1,
    show (z.1:ℝ) * z.2.val.2.1 ≤ (z.1:ℝ) * z.2.val.1 from
      mul_le_mul_of_nonneg_left z.2.property.2 z.1.property.1⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro z; simp
  map_one_left := by intro z; simp

theorem count_zero (v : C₁ Z.TotalSpace) :
    (lift (fun _ : Z.TotalSpace => (1:ℤ))) (boundary1 v) = 0 := by
  let aug := lift (fun _ : Z.TotalSpace => (1:ℤ))
  suffices h : aug.comp boundary1 = 0 from DFunLike.congr_fun h v
  apply lift_ext
  intro u
  simp [aug,boundary1]

theorem liftTurn (t : Path x x) (ht : deg (cls t) = 1) :
    ∃ (p : C₁ Z.TotalSpace) (a : Z.TotalSpace), push₁ (project Z) p = of t.toContinuousMap ∧
      boundary1 p = push₀ (translation R) (of a) - of a := by
  have h := R.monodromy t 0
  rw [transport,ht,zero_add] at h
  obtain ⟨q,hq⟩ := h
  refine ⟨of q.toContinuousMap,⟨x,(0:ℤ)⟩,?_,?_⟩
  · exact congrArg of (show (project Z).comp q.toContinuousMap = t.toContinuousMap from
      ContinuousMap.ext hq)
  · rw [boundary1,lift_apply_of]
    change of (q 1) - of (q 0) =
      of (⟨x,(1:ℤ)+0⟩ : Z.TotalSpace) - of (⟨x,(0:ℤ)⟩ : Z.TotalSpace)
    rw [Path.source,Path.target]
    rfl

theorem shift : Shift_Stmt := by
  intro Y _ b t H deg ht Z R
  refine ⟨?_,?_,?_⟩
  · intro c hc
    obtain ⟨m,y,hy⟩ := (H.one (push₁ (project Z) c) (by rw [natural₁,hc,map_zero])).exists
    obtain ⟨z,hz⟩ := liftChains (fun u : Tri Z.TotalSpace => (project Z).comp u)
      (liftSimplex R RudolphSmall.blow) y
    change push₂ (project Z) z = y at hz
    obtain ⟨p,a,hp,ha⟩ := liftTurn R t ht
    have h : push₁ (project Z) (c - boundary2 z - m • p) = 0 := by
      rw [map_sub,map_sub,← natural₂,hz,hy,map_zsmul,hp]
      abel
    obtain ⟨v,hv⟩ := kernel R expandI _ h
    change push₁ (translation R) v - v = c - boundary2 z - m • p at hv
    have eq := congrArg boundary1 hv
    rw [map_sub,natural₁,map_sub,map_sub,hc,zero₁,map_zsmul,ha] at eq
    have e := free₀ R (boundary1 v + m • of a) (by
      rw [map_add,map_zsmul,add_sub_add_comm,eq,smul_sub]; abel)
    have hm := congrArg (lift (fun _ : Z.TotalSpace => (1:ℤ))) e
    rw [map_add,count_zero,map_zsmul,lift_apply_of,map_zero,zero_add,zsmul_eq_mul,mul_one,Int.cast_id] at hm
    rw [hm,zero_smul,add_zero] at e
    rw [hm,zero_smul,sub_zero] at hv
    exact ⟨v,z,e,hv⟩
  · intro c hc
    obtain ⟨y,hy⟩ := H.two (push₂ (project Z) c) (by rw [natural₂,hc,map_zero])
    obtain ⟨z,hz⟩ := liftChains (fun u : Tet Z.TotalSpace => (project Z).comp u)
      (liftSimplex R expandTet) y
    change push₃ (project Z) z = y at hz
    have h : push₂ (project Z) (c - boundary3 z) = 0 := by
      rw [map_sub,← natural₃,hz,hy,sub_self]
    obtain ⟨v,hv⟩ := kernel R RudolphSmall.blow _ h
    change push₂ (translation R) v - v = c - boundary3 z at hv
    refine ⟨v,z,free₁ R _ ?_,hv⟩
    rw [← natural₂,← map_sub,hv,map_sub,hc,zero₂,sub_zero]
  · intro c y hy
    have h : boundary2 (push₂ (project Z) y) = 0 := by
      rw [natural₂,← hy,map_sub]
      have e : (push₁ (project Z)).comp (push₁ (translation R)) = push₁ (project Z) := by
        apply lift_ext
        intro u
        rfl
      rw [← AddMonoidHom.comp_apply,e,sub_self]
    obtain ⟨z,hz⟩ := H.two _ h
    obtain ⟨w,hw⟩ := liftChains (fun u : Tet Z.TotalSpace => (project Z).comp u)
      (liftSimplex R expandTet) z
    change push₃ (project Z) w = z at hw
    have q : push₂ (project Z) (y - boundary3 w) = 0 := by
      rw [map_sub,← natural₃,hw,hz,sub_self]
    obtain ⟨v,hv⟩ := kernel R RudolphSmall.blow _ q
    change push₂ (translation R) v - v = y - boundary3 w at hv
    have e := congrArg boundary2 hv
    rw [map_sub,natural₂,map_sub,zero₂,sub_zero,← hy] at e
    refine ⟨v,sub_eq_zero.mp (free₁ R _ ?_)⟩
    rw [map_sub]
    rw [sub_sub_sub_comm,e,sub_self]

end
end Frontier.RudolphShiftHomology
