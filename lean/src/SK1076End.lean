import SK1075End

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


open Erdos366.Noise Gauss
set_option maxHeartbeats 1200000
set_option maxRecDepth 42000

abbrev raw1076 {A : Type} (D : A → Type) (N : A → ℕ) (J P : Type) :=
  ((Σ a, Edge1074 (D a) (N a)) ⊕ J) ⊕ P

variable {A : Type} {D H : A → Type} {N : A → ℕ}
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] {J P : Type}

def place1076 (a : A) (i : Edge1074 (D a) (N a)) : raw1076 D N J P := .inl (.inl ⟨a,i⟩)

def common1076 (freq : ∀ a, ℕ → D a → ℝ) (t : A → ℝ) (S b ε : ℝ)
    (y : J → ℝ) (f : P → ℝ) : raw1076 D N J P → ℝ :=
  Sum.elim (Sum.elim (fun z => base1074 (freq z.1) (t z.1) S z.2 / b) y) (fun p => ε*f p)

def fee1076 (f : P → ℝ) : raw1076 D N J P → ℝ :=
  Sum.elim (fun _ => 0) f

def change1076 (W : ∀ a, Plan692 (H a) (D a) (N a)) (s : J → ℝ) :
    raw1076 D N J P → ℝ :=
  Sum.elim (Sum.elim (fun z => (W z.1).ρ ((align1074 (W z.1)).symm z.2)) s) (fun _ => 0)

omit [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] in
theorem clean1076 (freq : ∀ a, ℕ → D a → ℝ) (t : A → ℝ) (S b ε : ℝ)
    (y : J → ℝ) (f : P → ℝ) :
    (common1076 (N:=N) freq t S b ε y f + (-ε) • fee1076 f) =
      common1076 freq t S b 0 y f := by
  funext i
  rcases i with i | p <;> simp [common1076,fee1076]

theorem marked1076 (W : ∀ a, Plan692 (H a) (D a) (N a))
    (freq : ∀ a, ℕ → D a → ℝ) (t : A → ℝ) (S b ε κ M : ℝ)
    (y s : J → ℝ) (f : P → ℝ) (p : P) :
    state1075 (common1076 freq t S b ε y f) (change1076 W s) κ b M (some (.inr p)) = ε*f p := by
  change ε*f p + κ/b * 0 = _
  ring

theorem disk1076 (W : ∀ a, Plan692 (H a) (D a) (N a)) (b M : ℝ)
    (s : J → ℝ) (f : P → ℝ) (z : Option (raw1076 D N J P) → ℂ)
    (hz : ∀ j, ‖z j‖ = Real.exp (j.elim (-M) (fun j => change1076 W s j - b*fee1076 f j))) :
    ‖z none‖ = Real.exp (-M) ∧
    ∀ a, (fun i => z (edge1075 (W a) (place1076 a) (some i))) ∈ disk (W a).ρ := by
  refine ⟨hz none,fun a => torus_subset _ ?_⟩
  exact (onDisk1075 (W a) (place1076 a) (change1076 W s) (fee1076 f)
    (fun _ => rfl) (fun _ => rfl) b M z hz).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw1076
#print axioms Erdos366.Skeleton.Neutral.place1076
#print axioms Erdos366.Skeleton.Neutral.common1076
#print axioms Erdos366.Skeleton.Neutral.fee1076
#print axioms Erdos366.Skeleton.Neutral.change1076
#print axioms Erdos366.Skeleton.Neutral.clean1076
#print axioms Erdos366.Skeleton.Neutral.marked1076
#print axioms Erdos366.Skeleton.Neutral.disk1076
