import SK1707End
import SK1710End
import SK1721End
import SK1559Cells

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


open Erdos366.Raise Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.BatchGate Erdos366.RingGate Finset
open scoped NumberField BigOperators
set_option maxHeartbeats 990000
set_option maxRecDepth 18500
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {A : Type} [Fintype A] (u : Readings E A G)
  (α : Fin u.A) (b : Fin (batch G))
open Erdos366.Skeleton.BasisUse
variable {m : ℕ} (C : Matrix (Fin m) A (𝓞 E)) (B : Fin m → Fin m → E)
    (gain : Fin m → ℝ) (ord : A ≃ Fin (Fintype.card A)) (f : A → ℝ)
    {q N r s : ℕ} {H : ℝ}

theorem recovered1730 (g : Gal(E/ℚ)) (D : Band)
    (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N) (hr : q+N-1 ≤ r) (hs : r < s)
    (hH : 0 ≤ H) (ha : 0 ≤ u.floor α)
    (he : D.hi*(u.floor α+H/2+H/(2*(G:ℝ)^2)) ≤ Erdos366.Rho.top v.resPrime N r s)
    (secure : secure1666 v.resPrime.val (Matrix.of fun i z => ∑ k, B i k * (C k z : E)) gain ord f)
    (safeB : ∀ i, 0 < gain i → ∀ k, safe v.resPrime.val (B i k))
    (lim : ∀ i, gain i/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2)) (c : A)
    (Y : Read Z.series (fun _ => u.env)) :
    let a := u.floor α+H/2
    let X := fun j => signal u α b (ident1615 E A j)
    Read.tap (up a) (fun _ => X c) ≤ Y →
    (∀ z, ord z < ord c → Read.tap (up (a+H/(2*(G:ℝ)^2))) (fun _ => X z) ≤ Y) →
    (∀ i, 0 < gain i →
      (arithmetic Z u.out (incl v) g 0 q r s (D.up 0 (a+gain i/(G:ℝ)^2))).read
        (fun _ y => ∑ j, red1664 v.resPrime.property r (∑ k, B i k * (C k j : E)) *
          modO (v.resPrime.val^r) (X j y)) ≤ Y) →
    jet1559 u Z g q r s D (a + f c/(G:ℝ)^2) (X c) ≤ Y := by
  intro a X mid prev rows
  have h₀ : 0 ≤ a := add_nonneg ha (div_nonneg hH (by norm_num))
  have h₁ : 0 ≤ H/(2*(G:ℝ)^2) := by positivity
  exact literal1707 Z u.out g D hκ hq hn hr hs h₀ h₁ he secure
    (fun i hi j => integral1710 C (safeB i hi) j) (fun i _ => lim i)
    X (fun j => typed1721 u α b _) Y c mid prev rows

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recovered1730
