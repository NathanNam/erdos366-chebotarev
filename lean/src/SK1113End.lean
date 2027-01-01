import SK1112End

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


open Matrix MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 1650000
set_option maxRecDepth 45000
variable {H D K F ν X : Type} [Fintype D] [DecidableEq D] [Fintype H]
    [Field K] [Field F] {N : ℕ} (W : Plan692 H D N) {φ : K →+* ℂ}
    (R : Run692 K W φ) (ι : K →+* F) (m : Edge1074 D N → ν)
    (a c : D → Fin (N+1) → X → F)
local notation "P₀" => MvPolynomial (Option ν) F
local notation "f₀" => (MvPolynomial.C.comp ι : K →+* P₀)
local notation "t₀" => (MvPolynomial.X none : P₀)

def point1113 (u : X) (j : Fin (N+1)) (i : D) : P₀ :=
  C (a i j u)

def wire1113 (i : D) : Fin (N+1) → ν :=
  Fin.cases (m (.inl i)) (fun k => m (.inr (k,i)))

def axes1113 (h : H) : P₀ := MvPolynomial.X (some (m (align1074 W h)))

def ray1113 (u : X) : D → P₀ :=
  let z := axes1113 (F:=F) W m
  line674 f₀ z t₀ (reverse1111 (point1113 (ν:=ν) a u))
    (reverse1111 (point1113 (ν:=ν) c u)) (point1113 a u (Fin.last N))
    R.ps W.e (R.B.map f₀) (eval₂Hom f₀ z ∘ R.r)

theorem residue1113 (u : X) (i : D) :
    1 - t₀ ∣ ray1113 W R ι m a c u i -
      rename some (chain1101 (wire1113 m i) (a i) u) := by
  let z : Edge1074 D N → P₀ := fun e => MvPolynomial.X (some (m e))
  have h := aligned1112 W R f₀ z t₀ (point1113 a u)
    (reverse1111 (point1113 c u)) (R.B.map f₀)
    (eval₂Hom f₀ (axes1113 W m) ∘ R.r) i
  let v : Fin (N+1) → P₀ := Fin.cases (z (.inl i)) (fun j => z (.inr (j,i)))
  have hv : v = fun j => MvPolynomial.X (some (wire1113 m i j)) := by
    funext j
    cases j using Fin.cases <;> simp [v,z,wire1113]
  change 1 - t₀ ∣ ray1113 W R ι m a c u i - ∑ j, prod333 v j * point1113 a u j i at h
  rw [hv] at h
  simp only [chain1101,map_sum,map_mul,map_prod,rename_X,rename_C]
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.point1113
#print axioms Erdos366.Skeleton.Neutral.wire1113
#print axioms Erdos366.Skeleton.Neutral.axes1113
#print axioms Erdos366.Skeleton.Neutral.ray1113
#print axioms Erdos366.Skeleton.Neutral.residue1113
