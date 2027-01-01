import DB12Raw
import DB12Slots

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases
open Erdos366.UniformStep (width Fits)
variable {β E : Type} [Field E] [NumberField E] {H : ℕ}
variable {σ : Type} [Fintype σ] {C : ℝ} {k e : ℕ}
  {P : Pair β E → σ → List (Entry β E)} {D : Pair β E → ℕ → ℝ}
  {n : σ → ℕ} {T : σ → ℝ} {a : Pair β E × Piece → Fin H}

def active (P : Pair β E → σ → List (Entry β E)) (D : Pair β E → ℕ → ℝ)
    (e m : ℕ) : Set (Pair β E × Piece) :=
  {b | b.2 ∈ pool left width (P b.1) (D b.1) e m}

theorem active_mono {m : ℕ} (hm : m ≤ k) :
    active P D e m ⊆ active P D e k := by
  intro b hb
  obtain ⟨W,hW⟩ := pool_prefix left width (P b.1) (D b.1) e hm
  change b.2 ∈ pool _ _ _ _ _ _
  rw [hW]
  exact List.mem_append.mpr (Or.inl hb)

def block (P : Pair β E → σ → List (Entry β E)) (D : Pair β E → ℕ → ℝ)
    (e : ℕ) (n : σ → ℕ) (a : Pair β E × Piece → Fin H) (j : Fin H)
    (s : σ) (h : Pair β E → ℝ) (hh : ∀ i, 0 ≤ h i) (i : Pair β E) :=
  raw j (fun b => a (i,b)) i (h i) (hh i) (P i s) (pool left width (P i) (D i) e (n s))

theorem blank {s : σ} (empty : ∀ i, P i s = []) (j j' : Fin H) (h : Pair β E → ℝ)
    (hh : ∀ i, 0 ≤ h i) :
    block P D e n a j s h hh = block P D e n a j' s h hh := by
  funext i
  simp only [block,raw,empty i,List.map_nil]

end
end Erdos366.CommonCuts
