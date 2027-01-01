import SK743End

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


open Matrix Erdos366.A6 Erdos366.Chain Erdos366.Noise WindowPrice Sensor
variable {D : Type} [LinearOrder D] [Fintype D]
    {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (α : ℝ) (s : Fin N → Bands D)
    (p : D → ℝ) (μ : ℕ → D → ℂ)
local notation "I₀" => D ⊕ (Fin N × D)
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem plan744 (hp : ∀ i, 0 < p i)
    (hi : Function.Injective (fun i : D => (P.base i).lo))
    (hc : ∀ i k, ratio (P.base i) = ratio (P.base k))
    (hl : ∀ j i k, (fun i : D => (P.base i).lo) i < (fun i : D => (P.base i).lo) k → (s j).p k < (s j).p i)
    (hh : ∀ j i k, (fun i : D => (P.base i).lo) i < (fun i : D => (P.base i).lo) k → (s j).q k < (s j).q i) :
    ∃ (W : Plan692 I₀ D N) (b : Fin N → Link I₀ D),
      normalized692 P W α ∧ W.bs = List.ofFn b ∧ W.e = Sum.inl ∧ W.l = (fun i : D => (P.base i).lo) ∧
      W.p = p ∧ W.μ = μ ∧
      (∀ i, W.ρ (W.e i) = center692 P α i + Real.log (inlet (tail p) W.bs i i).re) ∧
      (∀ (j : Fin W.bs.length) i, W.ρ ((W.bs.get j).e i) =
        Real.log ((W.bs.get j).U i i).re + Real.log (inlet (tail p) (W.bs.drop (j.val+1)) i i).re) ∧
      ∀ j, (b j).l = (fun (j : Fin N) (i : D) => (bandAt (P.base i) j.succ.val).lo) j ∧ (b j).G.trace.re ≤ (s j).cap ∧
        (∀ z : ℂ, (star ((s j).x z) ⬝ᵥ (b j).G *ᵥ (s j).x z -
          (s j).x z ⬝ᵥ (b j).K *ᵥ (s j).x z).re = (s j).r * ‖z‖^2) ∧
        ∃ L₀ U : Matrix D D ℝ, (b j).L = lift648 L₀ ∧ (b j).U = lift648 U ∧
          (s j).admissible (s j).chosenG (s j).chosenK L₀ U ∧ (s j).cost L₀ U = (s j).P0 := by
  have hiff (j : Fin N) (i k : D) : (fun (j : Fin N) (i : D) => (bandAt (P.base i) j.succ.val).lo) j i < (fun (j : Fin N) (i : D) => (bandAt (P.base i) j.succ.val).lo) j k ↔ (fun i : D => (P.base i).lo) i < (fun i : D => (P.base i).lo) k := by
    dsimp only
    rw [bandAt_lo,bandAt_lo,hc i k,div_lt_div_iff_of_pos_right (pow_pos (ratio_pos _) _)]
  have hinj (j : Fin N) : Function.Injective ((fun (j : Fin N) (i : D) => (bandAt (P.base i) j.succ.val).lo) j) := by
    intro i k he
    refine hi (le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_))
    · exact fun h => ((hiff j k i).mpr h).ne he.symm
    exact fun h => ((hiff j i k).mpr h).ne he
  choose b L₀ U hb using fun j : Fin N =>
    link740 (s j) (fun i => (Sum.inr (j,i) : I₀)) (fun i : D => (P.base i).lo) ((fun (j : Fin N) (i : D) => (bandAt (P.base i) j.succ.val).lo) j) (hinj j) (hl j)
      (fun i k h => hh j i k ((hiff j i k).mp h))
  have labels := labels741 b (fun j i => congrFun (hb j).1 i)
  have lower : ∀ a ∈ List.ofFn b, ∀ t i, a.L t i ≠ 0 → (fun i : D => (P.base i).lo) i ≤ (fun i : D => (P.base i).lo) t := by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := hb j
    exact h
  have ordered : ∀ a ∈ List.ofFn b, ∀ i k, (fun i : D => (P.base i).lo) i ≤ (fun i : D => (P.base i).lo) k → a.l i ≤ a.l k := by
    intro a ha i k h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    rw [(hb j).2.1]
    exact le_of_not_gt fun ht => h.not_gt ((hiff j k i).mp ht)
  have pos (a) (ha : a ∈ List.ofFn b) (i : D) :
      (0 < (a.L i i).re ∧ ((a.L i i).re : ℂ) = a.L i i) ∧
      (0 < (a.U i i).re ∧ ((a.U i i).re : ℂ) = a.U i i) := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨_,_,_,_,hL,hU,_,_,hpL,hpU,_⟩ := hb j
    rw [hL,hU]
    exact ⟨⟨hpL i,rfl⟩,hpU i,rfl⟩
  obtain ⟨W,hW,hb',he,hw,hp',hm,hx,hy⟩ :=
    plan743 P α hp μ List.length_ofFn labels hi lower ordered
      (fun a ha i => (pos a ha i).1) (fun a ha i => (pos a ha i).2)
  refine ⟨W,b,hW,hb',he,hw,hp',hm,?_,?_,?_⟩
  · rw [hb',he]
    exact hx
  · rw [hb']
    exact hy
  intro j
  obtain ⟨_,hj,_,_,hL,hU,ha,hc₀,_,_,_,htr,hq⟩ := hb j
  exact ⟨hj,htr,hq,L₀ j,U j,hL,hU,ha,hc₀⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.plan744
