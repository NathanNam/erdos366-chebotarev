import SK146Observe

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]

/-- A fixed packet and batch pair. The tap is a real component
of the longer test, evaluated with the target modulus r. -/
def coordinateTest (r : ℕ) (j : Places d a) (c : Current d) :
    WindowPrice.Test E (spare d a).env :=
  WindowPrice.Test.tap
    { literal (spare d a) j.1 j.2 (fun i => if c = i then 1 else 0) with m := r }
    ((G:ℝ)^250)

def ceilingPort {r : ℕ} [NeZero r] (h : r ∣ m) (j : Places d a) :
    TupleProbe d p v a Z m :=
  prefixPort (Current d) Z.series a.out h (a.floor j.1) ((G:ℝ)^250)

/- Use only the nonzero-modulus tap and the full output sector. -/
omit [IsGalois ℚ E] in
theorem coordinate_le {r : ℕ} [NeZero r] (h : r ∣ m) (j : Places d a) (c : Current d) :
    (coordinateTest d a r j c).read Z ≤
      zRead d p v a Z m j (ceilingPort d p v a Z m h j) := by

  rw [coordinateTest, WindowPrice.Test.read_tap]
  exact readCoordinate (I := a.out) Z h (a.floor j.1) ((G:ℝ)^250)
    (fun u : Current d =>
      (literal (spare d a) j.1 j.2 (fun i => if u = i then 1 else 0)).x)
    (fun u => (literal (spare d a) j.1 j.2 (fun i => if u = i then 1 else 0)).typed) c

omit [IsGalois ℚ E] in
theorem sumLiteral {C : Type} [Fintype C] (R : Readings E C G)
    (pr : Finset Nat.Primes) (l k : ℕ) {v₀ : FinPlace E} {κ : ℝ}
    (W : ScaledModel v₀ κ)
    (P₀ : Fin R.A × Fin (batch G) → Read W.series (fun _ => R.env))
    (g : C → C → 𝓞 E) (hg : ∀ c i, g c i = if c = i then 1 else 0)
    (hc : ∀ (j : Fin R.A × Fin (batch G)) (c : C),
      (WindowPrice.Test.tap
        { literal R j.1 j.2 (g c) with m := modulus pr (l+k) }
        ((G:ℝ)^250)).read W ≤ P₀ j) :
    (base R pr l + deeper R pr l k).read W ≤
      (base R pr l).read W ⊔ Finset.univ.sup P₀ := by
  have h₀ : g = fun c i => if c = i then 1 else 0 := funext fun c => funext (hg c)
  subst g
  exact sumReadings W (base R pr l)
    (fun j c => WindowPrice.Test.tap
        { literal R j.1 j.2 (fun i => if c = i then 1 else 0) with m := modulus pr (l+k) }
        ((G:ℝ)^250)) P₀ hc

theorem ceilingSupplies [NeZero (modulus b.pr (l+k))] (h : modulus b.pr (l+k) ∣ m) :
    fullReading d b p v a l k Z ≤
      withBase d b p v a l Z m (ceilingPort d p v a Z m h) := by
  refine sumLiteral (spare d a) b.pr l k Z
    (fun j => zRead d p v a Z m j (ceilingPort d p v a Z m h j))
    (fun c i => if c = i then 1 else 0) ?_ (coordinate_le d p v a Z m h)
  intro c i
  by_cases he : c = i
  · rw [ite_eq_left he, ite_eq_left he]
  · rw [ite_eq_right he, ite_eq_right he]

end
end Erdos366.Skeleton.Neutral
