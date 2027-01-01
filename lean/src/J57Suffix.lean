import J57Link
import J57Mask
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open scoped MatrixOrder ComplexOrder
variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)

variable {z y : ι → ℂ} {b : Link ι n} {bs : List (Link ι n)}

omit [Fintype ι] in
theorem now (h : Set.EqOn z y (used (b :: bs))) : z ∘ b.e = y ∘ b.e :=
  funext fun i => h ⟨b,List.mem_cons_self,i,rfl⟩

omit [Fintype ι] in
theorem later (h : Set.EqOn z y (used (b :: bs))) : Set.EqOn z y (used bs) := by
  rintro j ⟨d,hd,i,rfl⟩
  exact h ⟨d,List.mem_cons_of_mem b hd,i,rfl⟩

theorem same_rotation (h : Set.EqOn z y (used (b :: bs))) :
    rotateRow ρ b.e z = rotateRow ρ b.e y := by
  rw [rotation,rotation]
  exact congrArg diagonal (funext fun i => congrArg (scale ρ b.e i * ·) (congrFun (now h) i))

theorem same_suffix (h : Set.EqOn z y (used bs)) (a : ℕ → n → ℂ) (w : n → ℂ) :
    run w z (circuit ρ a bs) = run w y (circuit ρ a bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [circuit,run,from_factors,ih (later h),same_rotation ρ h]

theorem same_coeff (h : Set.EqOn z y (used (b :: bs))) :
    exactCoeff ρ T b bs z = exactCoeff ρ T b bs y := by
  simp only [exactCoeff,core,now h,same_rotation ρ h,same_suffix ρ (later h)]

theorem mask_coeff (b : Link ι n) (bs : List (Link ι n)) (z : ι → ℂ) :
    exactCoeff ρ T b bs ((used (b :: bs)).indicator z) = exactCoeff ρ T b bs z :=
  same_coeff ρ T (fun _ hj => Set.indicator_of_mem hj _)

def Restricted (S : Set ι) (P : MvPolynomial ι R) : Prop :=
  ∀ j ∉ S, Fits (fun m => m j = 0) P

def Legal (b : Link ι n) (bs : List (Link ι n)) (B : Triple n (MvPolynomial ι R)) : Prop :=
  ∀ k i, (Fits (Trans b.e b.l k i) (B.A k i) ∧ Restricted (used (b :: bs)) (B.A k i)) ∧
    (Fits (Local b.e b.l k) (B.P k i) ∧ Restricted (used (b :: bs)) (B.P k i)) ∧
    (Fits (Local b.e b.l k) (B.Q k i) ∧ Restricted (used (b :: bs)) (B.Q k i))

def Prepared (σ : R →+* ℂ) (δ : ℝ) : List (Link ι n) → Program ι n R → Prop
  | [], [] => True
  | b :: bs, (e,B) :: ps => e = b.e ∧ Legal b bs B ∧
    (∀ z ∈ disk ρ, Close (B.map (MvPolynomial.eval₂ σ z)) (exactCoeff ρ T b bs z) δ) ∧
    Prepared σ δ bs ps
  | _, _ => False

theorem prepared_edges {σ : R →+* ℂ} {δ : ℝ} {ps : Program ι n R}
    (h : Prepared ρ T σ δ bs ps) : ps.map Prod.fst = bs.map Link.e := by
  induction bs generalizing ps with
  | nil => cases ps <;> simp_all [Prepared]
  | cons b bs ih =>
    rcases ps with _ | ⟨⟨e,B⟩,ps⟩
    · exact False.elim h
    obtain ⟨rfl,_,_,ht⟩ := h
    simp only [List.map_cons,ih ht]
end
end Erdos366.Chain
