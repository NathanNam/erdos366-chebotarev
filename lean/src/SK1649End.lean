import SK1648End
import SK1645End
import SK1634End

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


open WindowPrice Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 1250000
set_option maxRecDepth 16500
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "F₀" => Alphabet d ⊕ Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "J" => Fin (G^2)
local notation "N" => Count d
omit [IsGalois ℚ E]

def contrast1649 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (p : J → Plan D₀ G) (j₀ : J) (M : J → Rows d)
    (T : J → Matrix (Fin N ⊕ Y₀) F₀ (𝓞 E))
    (H : ℝ) (h : Fin N → ℝ) (w : TestPrice E) (l : ℕ) (j : J) : ℝ :=
  let u := restrictTo D₀ (p j) (spare1595 d Y₀)
  let t := restrictTo D₀ (p j₀) (reduced1633 d Y₀)
  let b := H/(2*(G:ℝ)^2)
  let V := b * shiftSlope187 t pr l (Fintype.card (Current d)) (reserveDepth d p₀ G)
  let e := index1604 d
  charge1646 w u pr l (pad232 (Equiv.refl F₀) (M j)) (Sum.elim h (fun _ => H)) +
    charge1646 w u pr l ((T j).submatrix e.symm id) (levels1606 d e H h) -
    2 * charge1646 w u pr l (ident1615 E F₀) (fun _ => H/2) -
    2 * (charge1646 w (shiftObs187 t (H/2)) pr l (ident1615 E U₀) (fun _ => b) - V)

theorem recover1649 (sys : WindowPrice.System E) (v : FinPlace E)
    (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (p : J → Plan D₀ G) (j₀ : J) (M : J → Rows d)
    (T : J → Matrix (Fin N ⊕ Y₀) F₀ (𝓞 E))
    (H : ℝ) (h : Fin N → ℝ) (q : J → Fin N → ℕ)
    (η ε : ℝ) (hg : 0 < G)
    (hs : ∀ j l, l ≤ 2*G^40 →
      let u := restrictTo D₀ (p j) (spare1595 d Y₀)
      let t := restrictTo D₀ (p j) (reduced1633 d Y₀)
      let b := H/(2*(G:ℝ)^2)
      let m := Fintype.card (Current d)
      let D := reserveDepth d p₀ G
      |increment u sys pr l (1 : Matrix F₀ F₀ (𝓞 E)) (fun _ => H/2) -
        H/2 * shiftSlope187 u pr l m D| ≤ ε ∧
      |increment (shiftObs187 t (H/2)) sys pr l (1 : Matrix U₀ U₀ (𝓞 E)) (fun _ => b) -
        b * shiftSlope187 t pr l m D| ≤ ε)
    (hc : ∀ j, let e := index1604 d
      let u := restrictTo D₀ (p j) (spare1595 d Y₀)
      (prefixMean G fun l => front1613 d Y₀ sys pr (p j) l (M j) H h +
        increment u sys pr l ((T j).submatrix e.symm id) (levels1606 d e H h) -
        H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G)) ≤
        delta1614 d (M j) (q j) H h +
          (ε + discrepancy d (XZ d (retain1595 d Y₀ (p j))) sys p₀ pr (M j) h + ε))
    (hhot : ∀ l : ℕ, 1 ≤ l → l ≤ G^40 → ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ Z : ScaledModel v κ,
      (∑ j, delta1614 d (M j) (q j) H h) - (G:ℝ)^2*η ≤
        ∑ j, contrast1649 d p₀ pr p j₀ M T H h Z.testPrice l j) :
    -(∑ j, discrepancy d (XZ d (retain1595 d Y₀ (p j))) sys p₀ pr (M j) h) / (G:ℝ)^2 ≤
      η + 6*ε := by
  let u := fun j => restrictTo D₀ (p j) (spare1595 d Y₀)
  let t := restrictTo D₀ (p j₀) (reduced1633 d Y₀)
  let b := H/(2*(G:ℝ)^2)
  let e := index1604 d
  let m := Fintype.card (Current d)
  let D := reserveDepth d p₀ G
  rw [← identEq1615 E F₀,← identEq1615 E U₀] at hs
  exact averaged1648 sys v u t pr
    (fun j => pad232 (Equiv.refl F₀) (M j)) (Sum.elim h (fun _ => H))
    (fun j => (T j).submatrix e.symm id) (levels1606 d e H h) H b η ε
    (fun j l => shiftSlope187 (u j) pr l m D)
    (fun l => b * shiftSlope187 t pr l m D)
    (fun j => delta1614 d (M j) (q j) H h)
    (fun j => discrepancy d (XZ d (retain1595 d Y₀ (p j))) sys p₀ pr (M j) h)
    hg (fun j l hl => (hs j l hl).1) (fun l hl => (hs j₀ l hl).2) hc hhot

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.contrast1649
#print axioms Erdos366.Skeleton.Neutral.recover1649
