import SK1162Tests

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


open Finset Real Erdos366.Chain
attribute [local instance] Test1162.fx Test1162.nx
set_option maxRecDepth 40000
variable {t : ℕ} (T : Fin t → Test1162 E)

/-- Spectral 3395–3410 and 3425–61. Use Fin (n+1) so the last
edge exists even though no window belongs to it. -/
structure Cascade1162 where
  n : ℕ
  m : ℕ
  hn : 0 < n
  hm : 0 < m
  page : Fin n → Fin t
  advance : ∀ j k : Fin n, k.val = j.val + 1 →
    (T (page k)).level = (T (page j)).level + 1
  col : ∀ j, Fin m → Fin (T (page j)).m
  sector : Sector
  edge : Fin (n+1) → Fin m → ℝ
  distinct : ∀ j, Function.Injective (edge j)
  legs : ∀ j i,
    let A := T (page j)
    let f := col j i
    full1162 A f ∧ (A.w f).cut.I = sector ∧
                   (A.band f).lo = edge j.castSucc i ∧ (A.band f).hi = edge j.succ i
  μ : Fin n → InfinitePlace E → Fin m → ℂ
  link : Fin n → InfinitePlace E → Link Unit (Fin m)
  outgoing : ∀ j v, (link j v).l = edge j.succ
  lower : ∀ j v s i, (link j v).L s i ≠ 0 → edge j.castSucc i ≤ edge j.castSucc s
  diag : ∀ j v i, 0 < ((link j v).L i i).re ∧ ((link j v).L i i).im = 0 ∧
    0 < ((link j v).U i i).re ∧ ((link j v).U i i).im = 0

def nodeTotal1162 (c : Cascade1162 T) (v : InfinitePlace E) (φ : E →+* ℂ) : ℝ :=
  let p := fun j i => c.sector.mass / c.edge j i
  (∑ j : Fin c.n,
    (charge746 (c.link j v) (fun a i =>
      φ (arg1162 (T (c.page j)) (c.col j i) a) - c.μ j v i) +
    tax807 (p j.castSucc) (p j.succ) (c.link j v))) +
    (1 - eulerMascheroniConstant)/2 * ∑ i, p (Fin.last c.n) i

/-- An injective assignment of all cascade cells to window occurrences.
The complement is assigned ordinary modes, with none for M and some V for R. -/
structure Partition1162 (φ : InfinitePlace E → (E →+* ℂ)) where
  k : ℕ
  c : Fin k → Cascade1162 T
  disjoint : Function.Injective (fun z : Σ a, Fin (c a).n × Fin (c a).m =>
    (⟨(c z.1).page z.2.1, (c z.1).col z.2.1 z.2.2⟩ : Σ u, Fin (T u).m))
  r : ∀ u, Fin (T u).m → Option (InfinitePlace E → ℝ)
  unchanged : ∀ a j i, r ((c a).page j) ((c a).col j i) = none
  legal : ∀ u i, match r u i with
    | none => full1162 (T u) i
    | some V => ∀ v x, ‖φ v (arg1162 (T u) i x)‖ ≤ exp (V v)

variable {φ : InfinitePlace E → (E →+* ℂ)} (P₀ : Partition1162 T φ)

def arch1162 (v : InfinitePlace E) : ℝ :=
  let used := Set.range (fun z : Σ a, Fin (P₀.c a).n × Fin (P₀.c a).m =>
    (⟨(P₀.c z.1).page z.2.1, (P₀.c z.1).col z.2.1 z.2.2⟩ : Σ u, Fin (T u).m))
  (∑ u, ∑ i, if (⟨u,i⟩ : Σ u, Fin (T u).m) ∈ used then (0 : ℝ) else
    match P₀.r u i with
    | none => modeM1162 (T u) i (φ v)
    | some _ => ((T u).w i).cut.I.mass * log 5 / ((T u).band i).lo) +
  ∑ a, nodeTotal1162 T (P₀.c a) v (φ v)

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : E →+* F} {S₀ : Gauss.System e}

/-- Spectral 5.4, prop:A1. Z and v₀ denote the fixed pre-mean
labs of 3095–3114, not a universal quantifier over price systems.
Using an eventually low common floor implements 3076–91. -/
def spectral54 (Z : Gauss.Zoom S₀) (v₀ : FinPlace E) : Prop :=
  ∀ (_ : IsGalois ℚ E) (_ : IsTotallyComplex E)
    (D : Set ℝ), D.Countable → Dense D →
  ∀ (κ : ℝ) (hk : 0 < κ) (V : Finset (FinPlace E)) (b : ℕ)
    (A : Fin b → Test1162 E), (∀ u, allowed1162 D (A u)) →
    (∀ u i x v, 1 < (v : FinPlace E).abv (arg1162 (A u) i x) → v ∈ V) →
  ∀ (σ : InfinitePlace E → (E →+* ℂ)), (∀ v, InfinitePlace.mk (σ v) = v) →
  ∀ (Q : Partition1162 A σ), ∀ᶠ a : ℝ in atBot,
    let C := fun u => value1162 (Z.coldLab v₀) (A u) a 0
    let W := fun (v : FinPlace E) u => Z.mean v κ (fun z =>
      value1162 (Z.thermalLab hk z) (A u) a 0)
    let C' := fun (v : InfinitePlace E) u => value1162 (Z.coldLab v₀) (A u) a
      (fun i => match Q.r u i with
        | some B => κ * B v
        | none => 0)
    (∑ u, ∑ v ∈ V, v.place.weight * (C u - W v u)) ≤
      ∑ v, (Place.inf v).weight * ((∑ u, (C' v u - C u)) + κ * arch1162 A Q v)

/-- The unshifted single fresh coordinate at -S (4713–15).
It separates, but cannot be passed as a zero-site copy to realization1158. -/
theorem floor54 (s : Plane) (hs : s ≠ 0) :
    let V := OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy s (id : Bool → Bool)
    V.Separates ∧ ¬ V.Has 0 id := by
  constructor
  · intro x y h
    exact h s rfl
  · intro h
    exact Bool.false_ne_true (h (x := false) (y := true) (fun e => (hs e.symm).elim))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Cascade1162
#print axioms Erdos366.Skeleton.Neutral.nodeTotal1162
#print axioms Erdos366.Skeleton.Neutral.Partition1162
#print axioms Erdos366.Skeleton.Neutral.arch1162
#print axioms Erdos366.Skeleton.Neutral.spectral54
#print axioms Erdos366.Skeleton.Neutral.floor54
