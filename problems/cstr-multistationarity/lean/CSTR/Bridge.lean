import CSTR.Field
import CSTR.Injective

/-! The light-weight field of `Field.lean` is the field of `Injective.lean`. -/

namespace CSTR.Bridge

theorem field_eq {n r : ℕ} : (@CSTR.F.field n r) = (@CSTR.Inj.field n r) := rfl

end CSTR.Bridge
