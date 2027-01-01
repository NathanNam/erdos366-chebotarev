import SK370Key
import SK369End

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
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
variable {M k j : ℕ} {X : ℝ} (T : Slots E M)
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "L[" n "," j "]" => Lowering (Supply T n j) (Move E n j)
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k

omit [IsGalois ℚ E] in
theorem displaced370 (he : Even n) (hX : 192 ≤ X)
    (v w : Move E n j) (a d : Line k)
    (eq : phase370 T v = phase370 T w)
    (hs : lineScore367 T (.inr v,a) ≤ lineScore367 T (.inr w,d))
    (g : Aut E) (u : ℝ) :
    sorted343 T W[n,j] (.inr v,a) X g u ≤ sorted343 T W[n,j] (.inr w,d) X g u := by
  rcases v with ⟨p,i,t,b⟩
  rcases w with ⟨q,l,t',b'⟩
  simp only [phase370,Prod.mk.injEq,eq_iff_iff] at eq
  rcases eq with ⟨hl,rfl,rfl,hn⟩
  let v : Move E n j := (p,i,t,b)
  let w : Move E n j := (q,l,t,b)
  let W := W[n,j]
  have ha : W.site (.inr v) = W.site (.inr w) := sameSite343 T hl
  have hh : (W.job (.inr v)).h = (W.job (.inr w)).h :=
    funext (fixedPick369 he p q t.val b i l hn true)
  have hd : (W.job (.inr v)).l = (W.job (.inr w)).l :=
    funext (fixedPick369 he p q t.val b i l hn false)
  refine sorted365 T W (.inr v,a) (.inr w,d) ha hh hd rfl hX ?_ g u
  have hm := pairLE364 (fun s : U[n,j,k] => Grade.pos s.2) (fun s => score366 T s.1)
    (i:=(.inr v,a)) (j:=(.inr w,d)) hs
  rcases hm with h|⟨h,hz⟩
  · exact Or.inl h
  · refine Or.inr ⟨h,?_⟩
    intro r s
    exact requestLE366 T (.inr v) (.inr w) hh hd (anchor343 T r)
      (highLE366 T b hl hz r) s


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.displaced370
