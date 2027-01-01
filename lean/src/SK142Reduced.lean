import SK141Joint

/-! Spectral 13118–13137. The reduced test contains only the scaled
background and the two sorts of prior readings. Its value is net of
that same scaled background. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open Erdos366.Skeleton.Depths
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable {C : Type} [Fintype C]

def net (r : Readings E C G) (price : WindowPrice.TestPrice E)
    (Y : WindowPrice.Test E r.env) : ℝ :=
  (price.cost Y - price.cost r.background) / normalizer r

def zeroTest (rows : Matrix (Padded d) (Coord n S) (𝓞 E)) (t : Coord n S → ℝ)
    (p : Plan d G) (pr : Finset Nat.Primes) (cap : ℝ) (l : ℕ) :
    WindowPrice.Test E (first d p).env :=
  base (first d p) pr l +
    extension (first d p) (pureBasis d rows) (Sum.elim (fun _ => cap) t)

def mixedTest (p : Plan d G) (pr : Finset Nat.Primes) (l : ℕ)
    (M : Matrix (TestIndex d) (Current d) (𝓞 E)) (h : TestIndex d → ℝ) :
    WindowPrice.Test E (XZ d p).env :=
  base (XZ d p) pr l + extension (XZ d p) (mixedRows d M) h

def usedFraction (G : ℕ) (m u : ℝ) : ℝ :=
  max (m / (G:ℝ)^300) (u / (G:ℝ)^250)

/-- m and u are the marker and prefix tops. The scale acts on tops only.
No basal or incremental taps occur in this test. -/
def reducedPrior (r : Readings E C G) (pr : Finset Nat.Primes) (l : ℕ) (m u : ℝ) :
    WindowPrice.Test E r.env :=
  r.background.scale (usedFraction G m u) +
    r.markers.scale (m / (G:ℝ)^300) + (prefixes r pr l).scale (u / (G:ℝ)^250)

def reducedMean (r : Readings E C G) (price : WindowPrice.TestPrice E)
    (pr : Finset Nat.Primes) (l : ℕ) (m u : ℝ) : ℝ :=
  (price.cost (reducedPrior r pr l m u) -
    price.cost (r.background.scale (usedFraction G m u))) / normalizer r

def reducedCapacity (p : Plan d G) (j : C → Alphabet d)
    (pr : Finset Nat.Primes) (l : ℕ) (m u : ℝ) : ℝ :=
  let bill := fun (s : ℝ) (hs : 0 < s) (U : Labels E L) =>
    ∑ z ∈ U, logSize (expanded d z.1 z.2.2 s hs G) * (p.tag z.1).mass * m
  ((∑ a : Fin p.A, ∑ c : C,
     (bill p.κ₀ p.pos (now d p (j c)) + bill 1 one_pos (p.old a) +
       p.out.mass * Module.finrank ℚ E * Real.log (modulus pr l) * u)) *
       batch G) / normalizer (restrictTo d p j)

def reducedBound (p : Plan d G) (j : C → Alphabet d)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    (v : FinPlace E) (m u : ℝ) (Y : WindowPrice.Test E (restrictTo d p j).env) : Prop :=
  let r := restrictTo d p j
  let W := sys.W v p.κ₀
  reducedCapacity d p j pr l m u - reducedMean r W pr l m u -
    usedFraction G m u * (G:ℝ)^110 ≤ net r sys.C Y - net r W Y

/-- Conclusion for a fixed calibrated sequence and the increments of T⁰.
The threshold is before the prefix, place, reduced tops, mixed matrix
and increments. The mixed matrix has no entry bound in Lemma 8.9. -/
def reduced89 (rows : Matrix (Padded d) (Coord n S) (𝓞 E)) (t : Coord n S → ℝ)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (cap : ℝ)
    (q : ∀ G : ℕ, Plan d G) : Prop :=
  ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
    ∀ (v : FinPlace E) (m u : ℝ), 0 ≤ m → m ≤ (G:ℝ)^300 →
      0 ≤ u → u ≤ (G:ℝ)^250 → 0 < usedFraction G m u →
      reducedBound d (q G) (onX d) sys pr l v m u (zeroTest d rows t (q G) pr cap l) ∧
      ∀ M : Matrix (TestIndex d) (Current d) (𝓞 E), Function.Bijective M.mulVec →
        ∀ h : TestIndex d → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
          reducedBound d (q G) id sys pr l v m u (mixedTest d (q G) pr l M h)

end
end Erdos366.Skeleton.Calibration
