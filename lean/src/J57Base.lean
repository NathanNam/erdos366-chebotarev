import E57Source
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

structure Triple (n R : Type) where
  A : Matrix n n R
  P : Matrix n n R
  Q : Matrix n n R

def act (B : Triple n R) (v : n → R) (D : R) (s a t : n → R) : n → R :=
  a + diagonal v *ᵥ s + (1 - D) • (B.A *ᵥ s + B.P *ᵥ a + B.Q *ᵥ t)

def Triple.map {S : Type} (B : Triple n R) (f : R → S) : Triple n S :=
  ⟨B.A.map f,B.P.map f,B.Q.map f⟩

abbrev Program (ι n R : Type) [CommRing R] :=
  List ((n → ι) × Triple n (MvPolynomial ι R))

def output {S : Type} [CommRing S] (σ : R →+* S) (z : ι → S) (D : S)
    (a t : ℕ → n → S) (u : n → S) : Program ι n R → n → S
  | [] => u
  | (e,B) :: ps => act (B.map (MvPolynomial.eval₂ σ z)) (z ∘ e) D
      (output σ z D a t u ps) (a ps.length) (t ps.length)

def Small (x : n → ℂ) (H : ℝ) : Prop := ∀ i, ‖x i‖ ≤ H

def Bound (B : Triple n ℂ) (c : ℝ) : Prop :=
  ∀ k i, ‖B.A k i‖ ≤ c ∧ ‖B.P k i‖ ≤ c ∧ ‖B.Q k i‖ ≤ c

def Close (B' B : Triple n ℂ) (δ : ℝ) : Prop :=
  ∀ k i, ‖B'.A k i - B.A k i‖ ≤ δ ∧ ‖B'.P k i - B.P k i‖ ≤ δ ∧ ‖B'.Q k i - B.Q k i‖ ≤ δ
end
end Erdos366.Chain
