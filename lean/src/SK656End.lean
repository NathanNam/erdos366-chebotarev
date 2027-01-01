import SK655End
import SK652End
import N57Phases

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

open Erdos366.Change Erdos366.Noise Erdos366.Chain
variable {K : Type} {bs : List (Erdos366.Chain.Link K ι)} {e : ι → K}

variable [Fintype K] {ρ : K → ℝ} {z : K → ℂ}

open Erdos366.Head
variable {A : Type} {r : ℝ}

omit [Fintype K] in
theorem common656 (bs : List (Erdos366.Chain.Link K ι)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ b ∈ bs, ‖central b‖ ≤ r := by
  induction bs with
  | nil => exact ⟨0,le_rfl,zero_lt_one,by simp⟩
  | cons b bs ih =>
    obtain ⟨r,hp,hr,h⟩ := ih
    have hh : ‖central b‖ < 1 := (node_factors b.gp b.ks b.pd b.gu b.gl).2.1
    refine ⟨max r ‖central b‖,hp.trans (le_max_left _ _),max_lt hr hh,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with h₀|hu'
    · subst u
      exact le_max_right _ _
    · exact (h u hu').trans (le_max_left _ _)

variable (x : A → ℕ → ι → ℂ) (μ : ℕ → ι → ℂ)
  (key : ℕ → ι → K) (hk : ∀ j, Function.Injective (key j))

omit [Fintype K] in
theorem length656 (bs : List (Erdos366.Chain.Link K ι)) :
    (signals x μ key hk bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [signals,List.length_cons,ih]

theorem coupling656 (ρ : K → ℝ) (s : A) (hr : ∀ b ∈ bs, ‖central b‖ ≤ r) :
    ∀ D ∈ nodes (family ρ (signals x μ key hk bs) s), ‖D.node.C‖ ≤ r := by
  induction bs with
  | nil => simp [signals,nodes,family]
  | cons b bs ih =>
    simp only [signals,nodes,family,List.map_cons]
    intro d hd
    rcases List.mem_cons.mp hd with he|hd'
    · subst d
      exact hr b List.mem_cons_self
    · exact ih (fun t ht => hr t (List.mem_cons_of_mem b ht)) d hd'

variable [DecidableEq K]

def observe656 (T : H) (b : ι → K) (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (z u : K → ℂ) (ω : ℂ) (N : ℕ) (s : A) : ℝ :=
  𝔼 c : K → Fin 4,
    (let y := fun i => u i * fourth (c i)
     𝔼 p : Fin bs.length → Fin N, score655
      (Erdos366.Head.state ρ T bs e μ (phase653 hb ω p * z)
         (fun j => x s j + y ∘ key j) (y ∘ b)))

theorem test656 (T : H) (b : ι → K) (hi : Function.Injective b)
    (hb : Function.Bijective (Erdos366.Affine.label bs e)) (hz : z ∈ torus ρ)
    (u : K → ℂ) (hu : ∀ j, ‖u j‖ = 1) (s : A)
    (hw : IsPrimitiveRoot ω N) (hp : 0 ≤ r) (hr : r < 1)
    (hc : ∀ b ∈ bs, ‖central b‖ ≤ r) (k : ℕ) (hk₀ : 0 < k) (hn : 2*k+2 < N) :
    observe656 (ρ:=ρ) x μ key T b hb z u ω N s ≤
      (1+loss642 r k)^bs.length * ((Tᴴ*T).trace +
        Erdos366.Noise.totalCost (family ρ (signals x μ key hk bs) s)).re := by
  let ds := family ρ (signals x μ key hk bs) s
  have hlen : ds.length = bs.length := by
    unfold ds
    rw [family,List.length_map,length656]
  have hh := noise652 u hu hw T b hi z ds
    ((family_torus ρ (signals x μ key hk bs) e hz).1 s)
    (coupling656 x μ key hk ρ s hc) hp hr k hk₀ hn
  rw [hlen] at hh
  refine le_trans ?_ hh
  unfold observe656
  refine expect_le_expect fun c _ => ?_
  exact (input655 x μ key hk hb hw (by omega) hz s T b (fun i => u i * fourth (c i))).le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common656
#print axioms Erdos366.Skeleton.Neutral.length656
#print axioms Erdos366.Skeleton.Neutral.coupling656
#print axioms Erdos366.Skeleton.Neutral.observe656
#print axioms Erdos366.Skeleton.Neutral.test656
