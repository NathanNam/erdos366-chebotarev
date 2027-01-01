import AQ76Plan
import AQ76Reduce

namespace Erdos366.CascadeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : Env X} {I B C D J K : Sector} {p q : Plan} {H S s Y Z : ℝ}
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

def stageRead (T : Series u) (p : Plan) (A : Env X) (J : Sector)
    (v : X → Vec ι) (H s : ℝ) : Read T (fun _ : α => env p A J ι) :=
  readings T (env p A J ι) v p.p₁ p.p₂ p.d₁ p.d₂ H s

/-- A second pair of cuts adds two factors. Pull back the first six
readings along the projection to their original assignment space. -/
def joined (T : Series u) (p q : Plan) (A : Env X) (J K : Sector)
    (v : X → Vec ι) (v' : Stage p X ι → Vec ι) (H s : ℝ) :
    Read T (fun _ : α => env q (env p A J ι) K ι) :=
  (stageRead T p A J v H s).comap (fun _ => previous q (Stage p X ι) ι) ⊔
    stageRead T q (env p A J ι) K v' H s

abbrev Full (p q : Plan) (X ι : Type) := Stage q (Stage p X ι) ι

def prior (q : Plan) (w : W.Val (fun _ => Stage q X ι)) :
    W.Val (fun _ => X) := fun i t => previous q X ι (w i t)

theorem pullback {v : X → Vec ι} {v' : Stage p X ι → Vec ι}
    {w : W.Val (fun _ => Full p q X ι)}
    (hw : W.Sees (joined T p q A J K v v' H s) w) :
    W.Sees (stageRead T p A J v H s) (prior q w) ∧
    W.Sees (stageRead T q (env p A J ι) K v' H s) w := by
  obtain ⟨h,k⟩ := World.sees_sup.mp hw
  have f : ∀ᶠ _i : α in u, (env q (env p A J ι) K ι).Local (env p A J ι)
      (previous q (Stage p X ι) ι) :=
    .of_forall fun _ => project q (env p A J ι) K ι
  exact ⟨((World.sees_comap f).mp h).2,k⟩

end
end Erdos366.CascadeGate
