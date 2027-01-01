import BX78Layout
import RootBill

namespace Erdos366.AlignGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 7500
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.QuotientTerm Erdos366.Projection
open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.BillGate
open Erdos366.RingGate Erdos366.AgreeGate Erdos366.DigitMotion
open Erdos366.SiteGate Erdos366.VectorGate
open Erdos366.FreshGate (ambient)
open NumberField Module
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice

open Erdos366.MomentProof (LogPrices)
open Erdos366.JointGate Erdos366.SameGate
open Erdos366.FreshGate (strip)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open scoped Topology

variable {F : Type} [Field F] [NumberField F]

/-- The uniform part of the ring system. Use its first clause, which
allows the arithmetic construction to choose the sites and matrices. -/
def UniformRing (P : WindowPrice.System F) (S : Shape) (R : ℝ) (G : ℕ) :=
  ∀ (v : FinPlace F) (Z : ScaledModel v 0), Z.testPrice.SameTaps P.C →
    ∀ (O V : Type) [CommRing O] [Fintype V] (b : ℕ) (A : Sites O V b),
      Arithmetic Z.series S G R (strip 0 ((offset G)^2/2) (by unfold offset; positivity)) A

theorem zero_system (F : Type) [Field F] [NumberField F] :
    ∃ P : WindowPrice.System F, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
      ∀ (S : Shape) (R : ℝ), ∀ᶠ G : ℕ in atTop, UniformRing P S R G := by
  obtain ⟨P,existsZ,go⟩ := ring_system F
  refine ⟨P,existsZ,fun S R => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (go S R)] with G h
  exact fun v Z same => (h v Z same).1

/-- Every scaled model carries a sequence tending to infinity on the
full index set, regardless of the cardinality of either factor. -/
theorem model_limit {v : FinPlace F} (Z : ScaledModel v 0) :
    Tendsto (fun j : Z.ι => Z.b j.1) (Z.U : Filter Z.ι) atTop :=
  Z.tendsto_b.comp Z.tendsto_fst

/-- The sum of the actual logarithmic volumes, before normalization. -/
theorem volume {E β : Type} [Field E] [NumberField E] [Fintype β]
    {b : ℕ} {L : β → Set (Fin b → 𝓞 E)} {w g : ℝ} {c : β → ℝ}
    (p : ∀ i, LogPrices E (c i * w) g (L i)) (total : ∑ i, c i = 1) :
    ∑ i, Real.log (Nat.card ↥(L i)) = (b:ℝ)*finrank ℚ E*w := by
  simp_rw [fun i => (p i).2.2.1]
  rw [← Finset.mul_sum,← Finset.sum_mul,total,one_mul]

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {E V β Y : Type} [Field E] [NumberField E] [Fintype V] [Fintype β]
    {G D : ℕ} {A : Sites (𝓞 E) V (batch G)}
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {L : β → Set (Fin (batch G) → 𝓞 E)}
    [fi : ∀ i, Fintype ↥(L i)] [ne : ∀ i, Nonempty ↥(L i)]
    {tag : β → Sector} {t : Tree β Unit} {h s : ℝ}
    {v : Y → Vec (Fin (batch G) × Index E)}
    {k : ∀ i, Copy ((letters T tag (fun j => ↥(L j))).A i) Y}
    {Δ : Ctx T (fun i => (k i).V)}

/-- At the actual installed extension, specialize the uniform ring
bound using the directed layout and the exact measured volume. -/
theorem installed_lower {S : Shape} {B w c C R : ℝ} {d : β → V → ℕ} {n : V → ℕ}
    (system : Arithmetic T S (G:ℝ) R (rootSector t) A)
    (alignment : Aligned S (offset G) (rootSector t) n tag d t)
    (a : Labels A M L d)
    (vol : ∑ i, Real.log (Nat.card ↥(L i)) = (batch G:ℝ)*finrank ℚ E*w)
    (b : ImageRates A D M ambient t v (letters T tag (fun i => ↥(L i)))
      (fun _ => id) k Δ 1)
    (hc : 0 < c) (len : ∀ i, c*batch G ≤ n i)
    (hb : 1 ≤ B) (hi : ∀ i, (n i:ℝ) ≤ B)
    (limit : B ≤ (⌈Real.exp ((Real.log G)^2)⌉₊:ℝ) * (G:ℝ)^R)
    (hh : 0 ≤ h) (top : h ≤ marker G) (ready : Ready D (finrank ℚ E) G C) :
    Asymptotic.const u ((batch G:ℝ) * (rootSector t).mass *
      (h*finrank ℚ E*w*(1-rate S (offset G) (c*batch G)-penalty (levels S) (offset G) B))) -
      Erdos366.ShadowGate.budget u t G C (fun _ => 1) ≤
        Erdos366.ReplaceGate.charge Δ (fun i y => reduction A n
          (table A.pos A.delta (frame E) (v ((k i).top y)))) h := by
  have hn : ∀ i, 0 < n i := by
    intro i
    have z : 0 < (n i:ℝ) := lt_of_lt_of_le (mul_pos hc (by exact_mod_cast A.pos)) (len i)
    exact_mod_cast z
  have old := system n hn B hb hi limit β tag d t alignment M L a h hh
  exact Erdos366.RootBill.transfer a old hc vol len b hh top ready

end
end Erdos366.AlignGate
