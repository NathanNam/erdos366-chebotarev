import SK1076End
import SK1077End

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


open Gauss Erdos366.Noise
variable {A U K : Type} [Finite A] [Finite U] [Field K] [NumberField K]
    {H D : A → Type} {N : A → ℕ} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    [∀ a, Fintype (H a)]
    (W : U → ∀ a, Plan692 (H a) (D a) (N a)) (φ : U → K →+* ℂ)
    (freq : ∀ a, ℕ → D a → ℝ)
set_option maxHeartbeats 2300000
set_option maxRecDepth 75000

theorem family1078
    (run : ∀ u a, Run692 K (W u a) (φ u))
    (hstart : ∀ u a, (W u a).l = freq a 0)
    (hlink : ∀ u a (k : Fin (W u a).bs.length), ((W u a).bs.get k).l = freq a (k.val+1))
    (hi : ∀ a (k : Fin (N a)), Function.Injective (freq a (k.val+1)))
    (horder : ∀ a i, StrictMono fun k : Fin (N a+1) => freq a k.val i)
    (κ M r₀ α C : ℝ) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hC : 0 ≤ C)
    (hl : ∀ a (k : Fin (N a+1)) i, 2*r₀ ≤ freq a k.val i)
    (hd : ∀ u a i, |κ * (W u a).ρ i| ≤ α) :
    ∀ᶠ S : ℝ in atTop, ∀ t : A → ℝ, (∀ a, t a ≤ C*S) →
    ∀ (G₀ : Type) [Field G₀] [CharZero G₀] [Algebra.IsAlgebraic ℚ G₀] [IsAlgClosed G₀]
      (ι : K →+* G₀) (S₀ : Gauss.System ι) (Z : Gauss.Zoom S₀) (v : FinPlace K)
      (J P : Z.I → Type) [∀ j, Finite (J j)] [∀ j, Finite (P j)]
      (ε : ℝ) (y : ∀ j, J j → ℝ) (s : U → ∀ j, J j → ℝ) (f : ∀ j, P j → ℝ),
      let w := fun j => common1076 (N:=N) freq t S (Z.b j) ε (y j) (f j)
      ∀ u a, ambient1077 (W u a) (φ u) (freq a) (run u a) κ M r₀ α S (t a)
        G₀ ι S₀ Z v (fun _ => place1076 a) w (fun j => change1076 (W u) (s u j)) := by
  have h := eventually_all.mpr fun u => eventually_all.mpr fun a =>
    project1077 (W u a) (φ u) (freq a) (run u a) (hstart u a) (hlink u a)
      (by rw [(W u a).len]; exact hi a)
      (by rw [(W u a).len]; exact horder a) κ M r₀ α C h₀ ha hC
      (by rw [(W u a).len]; exact hl a) (hd u a)
  filter_upwards [h] with S hp t ht G₀ iG iCh iAl iCl ι S₀ Z v J P iJ iP ε y s f w u a
  exact hp u a (t a) (ht a) G₀ ι S₀ Z v (fun j => raw1076 D N (J j) (P j))
    (fun _ => place1076 a) w (fun j => change1076 (W u) (s u j)) (fun _ _ => rfl) (fun _ _ => rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.family1078
