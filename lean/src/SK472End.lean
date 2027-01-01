import SK332End
import SK342End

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


open Gauss Finset PowerPrice
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N) (b : ℝ)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "I₀" => (D → Fin (Nat.card (P.Assign b)))
set_option maxHeartbeats 2400000

theorem lower472 {ν F L : Type} [Field F] [Field L] (i : F →+* L)
    (a : ν → F) (c : ν → L) (ha : ∀ l, i (a l) = c l) (hc : phases209 c) :
    phases209 a ∧ ∀ o, i (lift209 a o) = lift209 c o := by
  constructor
  · intro l
    obtain ⟨n,hn,h⟩ := hc l
    exact ⟨n,hn,i.injective (by rw [map_pow,ha,h,map_one])⟩
  · rintro (_|l)
    · exact map_one i
    · exact ha l

theorem common472 (H : ℝ) {Λ V : Type} [Finite Λ] [Finite V]
    (χ : Λ → ν₀ → Ω) (hχ : ∀ j, phases209 (χ j))
    (Q : V → P.Assign b → I₀ → aux342 P b Ω)
    (h₀ : ∀ v x k, (∀ a, k a = 0) → Q v x k = 0) :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
    ∃ (R : Rig F (P.Assign b) P.Term) (g : Λ → ν₀ → F) (B : V → P.Assign b → I₀ → aux342 P b F),
        mapped332 R F.val.toRingHom = P.rig ι₀ 1 H true b ∧
        (∀ n : ℕ, 0 < n →
          extend197 F.val.toRingHom (protect332 R (route290 P b) (noise298 P b) n) =
            trial298 P H b (some n)) ∧
        (∀ j, phases209 (g j)) ∧
        (∀ j o, F.val.toRingHom (lift209 (g j) o) = lift209 (χ j) o) ∧
        (∀ v x k, MvPolynomial.map F.val.toRingHom (B v x k) = Q v x k) ∧
        (∀ v x k, (∀ a, k a = 0) → B v x k = 0) := by
  let C := V × P.Assign b × I₀
  let : Fintype C := Fintype.ofFinite C
  let f (t : C) := (Q t.1 t.2.1 t.2.2).coeffs
  let Z := (Set.finite_range (fun p : Λ × ν₀ => χ p.1 p.2)).toFinset
  obtain ⟨F,hF,hZ,R,hR,hY⟩ := field332 P H b (Z ∪ univ.biUnion f)
  have hc (j l) : χ j l ∈ F := by
    refine hZ _ (mem_union_left _ ?_)
    simp only [Z,Set.Finite.mem_toFinset]
    exact ⟨(j,l),rfl⟩
  let g (j l) : F := ⟨χ j l,hc j l⟩
  have hg (j) := lower472 F.val.toRingHom (g j) (χ j) (fun _ => rfl) (hχ j)
  have hmem (v x k) : Q v x k ∈ Set.range (MvPolynomial.map F.val.toRingHom) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    have hi : a ∈ F :=
      hZ a (mem_union_right _ (mem_biUnion.mpr ⟨(v,x,k),mem_univ _,ha⟩))
    exact ⟨⟨a,hi⟩,rfl⟩
  choose B hB using hmem
  refine ⟨F,hF,R,g,B,hR,hY,fun j => (hg j).1,fun j => (hg j).2,hB,?_⟩
  intro v x k hk
  apply MvPolynomial.map_injective F.val.toRingHom F.val.toRingHom.injective
  rw [hB,h₀ _ _ _ hk,map_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower472
#print axioms Erdos366.Skeleton.Neutral.common472
