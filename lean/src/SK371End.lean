import SK371Rank
import SK371Peaks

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Finset Interlace Station Submodule
open Census.Pivot Grade
variable {K I J : Type} [Field K] {k v : ℕ}
variable [Fintype I] [Fintype J]
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {q : Incoming I J k → ℕ} {b : I → ℕ} {a : Coord n J → ℕ}
  {o : Coord n (Remaining I J k) → ℕ} (D : Cut q b a o v)
  (B : I → Coord n J → K)
variable [NumberField K] {x y c d : K} {g : Aut K}
  (ρ : Option (Lowering I J) → ℕ)

theorem fresh371 (m : Lowering I J) (t : Fin (2*k)) (ht : live q v m t) :
    Head (priorities n (flex371 k ρ)) (level K (LiftChain.expand k B) q v) (.inr (m,some t))
      ((monomials (Remaining I J k) n x y c d g).row (.inr (m,some t))) := by
  refine scalarHead361 x y c d g (flex371 k ρ) _ (injective371 ρ k) _ _ (fresh_mem B m t ht) (by simp [LiftChain.fresh]) ?_
  intro a ha
  have hn : a ≠ .inr (m,some t) := by rintro rfl; exact lt_irrefl _ ha
  simp [LiftChain.fresh,hn]

theorem extra371 (hρ : Function.Injective ρ) (m : Lowering I J) (hm : peak371 ρ (level K (LiftChain.expand k B) q v) m) :
    Head (priorities n (flex371 k ρ)) (level K (LiftChain.expand k B) q v) (.inr (m,D.p m))
      ((monomials (Remaining I J k) n x y c d g).row (.inr (m,D.p m))) := by
  obtain ⟨z,hz,hi,hg⟩ := hm
  refine scalarHead361 x y c d g (flex371 k ρ) _ (injective371 ρ k) _ _ (Submodule.smul_mem _ (LiftChain.chain (1:K) (D.p m))
    (add_mem hz (sweep_mem B q v m))) ?_ ?_
  · rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,hi,sweep_peak D,add_zero]
    cases D.p m <;> simp [LiftChain.chain]
  intro a ha
  rw [Pi.smul_apply,Pi.add_apply]
  suffices z a + sweep q v m a = 0 by rw [this,smul_zero]
  have he := root371 ρ _ _ ha.le
  rcases (le_iff_lt_or_eq.mp he) with hl|hl
  · rw [hg a hl,sweep_off,zero_add]
    rintro t rfl
    exact lt_irrefl _ hl
  have hu := hρ hl
  rcases a with j|⟨m',l⟩
  · change some m = none at hu
    cases hu
  change some m = some m' at hu
  have hj := Option.some.inj hu
  subst m'
  have hp := position371 ρ m (D.p m) l ha.le
  have hn : D.p m ≠ l := by intro e; subst l; exact lt_irrefl _ ha
  have ht : pos (D.p m) < pos l := hp.lt_of_ne (fun h => hn (Grade.pos_inj h))
  obtain ⟨t,rfl,hLive⟩ := first_live D m l ht
  rw [hi,sweep_on,ite_eq_left hLive]
  simp [LiftChain.chain]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fresh371
#print axioms Erdos366.Skeleton.Neutral.extra371
