import SK1559End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 18000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
   (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap)
   (z : Fin q.p.A × Fin (Count d))

variable (b : Fin (batch G)) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

theorem filler1574 (g : Gal(E/ℚ)) (D : Band) (H : ℝ) (N r s : ℕ)
    (hκ : 0 < κ) (hn : 1 ≤ N) (hr : N ≤ r) (hs : r < s)
    (hH : 0 ≤ H) (he : D.hi * H ≤ Erdos366.Rho.top v.resPrime N r s)
    (R : Read Z.series (fun _ => (XZ d q.p).env))
    (hy : ∀ x : Fin q.p.A × Alphabet d, jet1559 (XZ d q.p) Z g 1 r s D H
      ((XZ d q.p).value x.1 b x.2) ≤ R) :
    jet1559 (XZ d q.p) Z g 1 r s D H (observed1554 d p₀ t q i z b) ≤ R := by
  refine Read.le_iff.mpr fun W₀ y hy₀ => ?_
  have hx := (literal (XZ d q.p) z.1 b (i.M z.2)).typed
  refine (sees1559 (XZ d q.p) H D.lo D.hi 1 r s g
    (observed1554 d p₀ t q i z b) hx y).mpr ⟨hy₀.assigns,?_⟩
  have eq : observed1554 d p₀ t q i z b = fun y =>
      ∑ x : Fin q.p.A × Alphabet d, coefficient1551 d p₀ t q i z x *
        (XZ d q.p).value x.1 b x.2 y := funext (expand1554 d p₀ t q i z b)
  rw [eq]
  refine weighted1555 hκ (le_refl 1) hn (by omega : 1+N-1 ≤ r) hs D.pos hH he univ
    (coefficient1551 d p₀ t q i z) (fun x j ω => (XZ d q.p).value x.1 b x.2 (y j ω)) ?_
  intro x _
  exact ((sees1559 (XZ d q.p) H D.lo D.hi 1 r s g _ ((XZ d q.p).typed x.1 b x.2) y).mp
    (hy₀.mono (hy x))).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.filler1574
