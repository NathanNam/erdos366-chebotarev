import SK252Phase

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {F X I : Type} [Field F] {ι : Fin 2 × I → Type}
local notation "ν₁" => Var X ι
variable (a : ∀ k, ι (0,k)) (b : ∀ k, ι (1,k)) (c : I → F)

def amp279 (C : Fin 2 × I → ℝ) (z : Option ν₁ → ℂ) (i : Fin 2 × I) (l : ι i) : ℂ :=
  (Real.exp (-C i) : ℂ) * z (some (.inl ⟨i,l⟩))

def vector279 (R : Rig F X ι) (C : Fin 2 × I → ℝ) (τ : F →+* ℂ)
    (z : Option ν₁ → ℂ) (x : X) (i : Fin 2 × I) (l : ι i) : ℂ :=
  amp279 C z i l * τ (R.coeff i l x)

def edge279 (k : I) : MvPolynomial ν₁ F :=
  MvPolynomial.C (c k) *
    MvPolynomial.X (.inl ⟨(0,k),a k⟩) * MvPolynomial.X (.inl ⟨(1,k),b k⟩)

def sheet279 [DecidableEq I] : Matrix (Fin 2 × I) (Fin 2 × I) (MvPolynomial ν₁ F) :=
  Matrix.blockDiagonal (fun k =>
    let p := edge279 (X := X) a b c k
    !![0,p;p,0])

def center279 (C : Fin 2 × I → ℝ) (τ : F →+* ℂ) (z : Option ν₁ → ℂ) (k : I) : ℂ :=
  (1-z none) * τ (c k) * amp279 C z (0,k) (a k) * amp279 C z (1,k) (b k)

def twist279 (τ : F →+* ℂ) (z : Option ν₁ → ℂ) (e : ν₁ → Bool) (o : Option ν₁) : ℂ :=
  τ (lift209 (sign226 F e) o) * z o

def eval279 [DecidableEq I] (τ : F →+* ℂ) (z : Option ν₁ → ℂ) (e : ν₁ → Bool) :
    Matrix (Fin 2 × I) (Fin 2 × I) ℂ :=
  (1-z none) • (sheet279 (X := X) a b c).map
    (MvPolynomial.eval₂Hom τ (twist279 τ z e ∘ some))

def flip279 (w : I → ℂ) (e : ν₁ → Bool) (k : I) : ℂ :=
  if e (.inl ⟨(0,k),a k⟩) then -(if e (.inl ⟨(1,k),b k⟩) then -w k else w k)
  else if e (.inl ⟨(1,k),b k⟩) then -w k else w k

theorem signal279 [∀ i, Fintype (ι i)] (R : Rig F X ι)
    (C : Fin 2 × I → ℝ) (τ : F →+* ℂ) (z : Option ν₁ → ℂ) (x : X) (e : ν₁ → Bool)
    (i : Fin 2 × I) :
    one251 C (fun j => R.signal τ (sig (twist279 τ z e ∘ some)) j x) i =
      ∑ l, if e (.inl ⟨i,l⟩) then -(vector279 R C τ z x i l) else vector279 R C τ z x i l := by
  rw [one251,Rig.signal,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases he : e (.inl ⟨i,l⟩) <;>
    simp [vector279,amp279,sig,twist279,lift209,sign226,he,mul_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.amp279
#print axioms Erdos366.Skeleton.Neutral.vector279
#print axioms Erdos366.Skeleton.Neutral.edge279
#print axioms Erdos366.Skeleton.Neutral.sheet279
#print axioms Erdos366.Skeleton.Neutral.center279
#print axioms Erdos366.Skeleton.Neutral.twist279
#print axioms Erdos366.Skeleton.Neutral.eval279
#print axioms Erdos366.Skeleton.Neutral.flip279
#print axioms Erdos366.Skeleton.Neutral.signal279
