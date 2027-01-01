import SK1079End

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

open Erdos366.Chain
theorem combined1080
    (hφ : ∀ u, ¬ ComplexEmbedding.IsReal (φ u))
    (B : ∀ a, D a → ℝ)
    (hn : ∀ u a i, (Real.exp ((W u a).ρ ((W u a).e i)) : ℂ) =
      (Real.exp (B a i) : ℂ) * inlet (tail (W u a).p) (W u a).bs i i)
    (R η : ℝ) (hR : 0 ≤ R) (he : 0 < η)
    (hstart : ∀ u a, (W u a).l = freq a 0)
    (hlink : ∀ u a (k : Fin (W u a).bs.length), ((W u a).bs.get k).l = freq a (k.val+1))
    (hi : ∀ a (k : Fin (N a)), Function.Injective (freq a (k.val+1)))
    (horder : ∀ a i, StrictMono fun k : Fin (N a+1) => freq a k.val i)
    (hl : ∀ a (k : Fin (N a+1)) i, 0 < freq a k.val i)
    (κ L : ℝ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ r₀ α : ℝ, 0 < r₀ ∧ 0 ≤ α ∧ L ≤ α ∧
    ∃ (run : ∀ u a, Run692 K (W u a) (φ u))
      (Z₀ : ∀ _ : U, ∀ a, Matrix (D a) (D a) (MvPolynomial (H a) K)),
    ∀ᶠ M : ℝ in atTop, (∀ u a, fit1068 (W u a) (φ u) (B a) R η M (run u a) (Z₀ u a)) ∧
    (∀ (J P : Type) (b : ℝ) (s : U → J → ℝ) (f : P → ℝ) (u : U)
      (z : Option (raw1076 D N J P) → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M) (fun j => change1076 (W u) (s u) j - b*fee1076 f j))) →
      ‖z none‖ = Real.exp (-M) ∧
        ∀ a, (fun i => z (edge1075 (W u a) (place1076 a) (some i))) ∈ disk (W u a).ρ) ∧
    ∀ᶠ S : ℝ in atTop, ∀ t : A → ℝ, (∀ a, t a ≤ C*S) →
    ∀ (G₀ : Type) [Field G₀] [CharZero G₀] [Algebra.IsAlgebraic ℚ G₀] [IsAlgClosed G₀]
      (ι : K →+* G₀) (S₀ : Gauss.System ι) (Z : Gauss.Zoom S₀) (v : FinPlace K)
      (J P : Z.I → Type) [∀ j, Finite (J j)] [∀ j, Finite (P j)]
      (ε : ℝ) (y : ∀ j, J j → ℝ) (s : U → ∀ j, J j → ℝ) (f : ∀ j, P j → ℝ),
      let w := fun j => common1076 (N:=N) freq t S (Z.b j) ε (y j) (f j)
      ∀ u a, ambient1077 (W u a) (φ u) (freq a) (run u a) κ M r₀ α S (t a)
        G₀ ι S₀ Z v (fun _ => place1076 a) w (fun j => change1076 (W u) (s u j)) := by
  obtain ⟨r₀,α,hr,ha,hL,hf,hd⟩ := bands1079 W freq hl κ L
  obtain ⟨run,Z₀,hfit⟩ := programs1079 W φ hφ B hn R η hR he
  refine ⟨r₀,α,hr,ha,hL,run,Z₀,?_⟩
  filter_upwards [hfit] with M hM
  exact ⟨hM,fun _ _ b s f u z => disk1076 (W u) b M (s u) f z,
    family1078 W φ freq run hstart hlink hi horder κ M r₀ α C hr ha hC hf hd⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.combined1080
