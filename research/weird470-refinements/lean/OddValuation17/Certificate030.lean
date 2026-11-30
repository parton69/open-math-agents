import OddValuation17.Certificate029

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk240 : Certificate := (P (P (P (S (State.search 10985 14280 73 3) chunk239) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) D) D) D) (E (J 237 D) D)) (E (J 243 D) D)) D) D) (E (J 265 D) D)) D) (E (J 283 D) D)) D) D) D) D) D) D) (E (J 391 D) D)) D) (E (J 447 D) D)) (E (J 483 D) D)) D) (E (J 587 D) D)) (E (J 659 D) D)) D) (E (J 901 D) D)) D) D) D) (E (J 5173 D) D))) D)) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 199 D) D)) (E (J 201 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) D) (E (J 225 D) D)) D) D) (E (J 239 D) D)) D) D) (E (J 253 D) D)) (E (J 259 D) D)) D) D) D) D) (E (J 297 D) D)) (E (J 305 D) D)) D) D) (E (J 341 D) D)) D) (E (J 371 D) D)) D) D) D) D) D) D) (E (J 579 D) D)) D) (E (J 711 D) D)) (E (J 809 D) D)) D) (E (J 1141 D) D)) (E (J 1459 D) D)) D) (E (J 3555 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk240 : (State.search 10985 14280 67 3).Closed :=
  checkCertificate_sound cert_chunk240 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk241 : Certificate := (P (P (P (P (S (State.search 10985 14280 67 3) chunk240) D) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 229 D) D)) D) D) D) D) D) (E (J 245 D) D)) (E (J 247 D) D)) D) (E (J 255 D) D)) (E (J 257 D) D)) D) D) D) D) (E (J 279 D) D)) (E (J 283 D) D)) D) D) (E (J 299 D) D)) D) D) (E (J 319 D) D)) D) (E (J 335 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 401 D) D)) (E (J 415 D) D)) D) D) D) D) (E (J 519 D) D)) (E (J 549 D) D)) D) D) (E (J 671 D) D)) D) (E (J 801 D) D)) D) D) D) D) D) D) (E (J 3549 D) D)) D)) D)) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 241 D) D)) D) (E (J 245 D) D)) D) D) D) D) D) (E (J 261 D) D)) D) D) D) D) D) (E (J 283 D) D)) (E (J 287 D) D)) D) (E (J 295 D) D)) (E (J 301 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 335 D) D)) D) D) (E (J 359 D) D)) D) D) (E (J 387 D) D)) D) (E (J 411 D) D)) D) D) (E (J 455 D) D)) D) D) (E (J 513 D) D)) (E (J 539 D) D)) D) D) D) D) (E (J 725 D) D)) (E (J 785 D) D)) D) D) (E (J 1063 D) D)) D) (E (J 1423 D) D)) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk241 : (State.search 10985 14280 59 3).Closed :=
  checkCertificate_sound cert_chunk241 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk242 : Certificate := (P (P (P (P (P (P (S (State.search 10985 14280 59 3) chunk241) D) D) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 421 D) D)) D) (E (J 433 D) D)) (E (J 441 D) D)) D) (E (J 457 D) D)) D) D) D) D) D) (E (J 517 D) D)) D) D) D) D) D) (E (J 607 D) D)) (E (J 625 D) D)) D) (E (J 669 D) D)) (E (J 695 D) D)) D) D) D) D) (E (J 869 D) D)) (E (J 917 D) D)) D) D) (E (J 1115 D) D)) D) D) (E (J 1447 D) D)) D) (E (J 1837 D) D)) D) D) (E (J 3211 D) D)) D) D) (E (J 16663 D) D))) (E (J 157 D) D))) D) D) (E (J 231 (P (P (P (P (P (P (P D D) D) (E (J 6303 D) D)) (E (J 8061 D) D)) D) D) (E (J 59673 D) D))) (E (J 257 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk242 : (State.search 10985 14280 47 3).Closed :=
  checkCertificate_sound cert_chunk242 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk243 : Certificate := (E (J 31 (P (P (P (P (S (State.search 65 84 41 3) chunk220) D) (S (State.power 65 84 37 1 2) chunk223)) D) D)) (E (J 37 (P (P (P (P (S (State.search 845 1098 47 3) chunk234) D) (S (State.power 845 1098 43 1 2) chunk236)) (E (J 595 (P (P (P (P (P D D) D) (E (J 76785 D) D)) (E (J 133747 D) D)) D)) (E (J 911 D) (E (J 923 D) D)))) D)) (E (J 37 (P (P (P (P (S (State.search 10985 14280 47 3) chunk242) D) (E (J 421 D) (E (J 543 D) D))) (E (J 795 D) (E (J 1481 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 1305 D) D)) D) D)) D) D) (E (J 83 (P (P (P D (E (J 1847 D) D)) D) D)) D)) (E (J 87 (P D (E (J 6211 D) D))) D)) D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 233 D) D)) D) (E (J 427 D) D)) (E (J 817 D) D)) D)) (E (J 37 (P (P D (E (J 817 D) D)) D)) (E (J 37 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk243 : (State.power 5 6 13 1 3).Closed :=
  checkCertificate_sound cert_chunk243 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk244 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 169 D) (E (J 171 D) D))) D) D) (E (P (P (P (P D D) (E (J 171 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) (E (J 173 D) D))) D) (E (J 177 D) (E (J 179 D) D))) D) D) (E (J 185 D) (E (J 187 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 175 D) (E (J 177 D) D))) D) (E (J 179 D) (E (J 181 D) D))) D) D) (E (J 187 D) (E (J 189 D) D))) D) D) (E (J 197 D) (E (J 199 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk244 : (State.search 55 72 149 3).Closed :=
  checkCertificate_sound cert_chunk244 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk245 : Certificate := (P (P (P (P (P (P (S (State.search 55 72 149 3) chunk244) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 185 D) (E (J 185 D) D))) D) D) (E (J 191 D) (E (J 193 D) D))) D) (E (J 197 D) (E (J 199 D) D))) D) D) (E (J 207 D) (E (J 209 D) D))) D) D) (E (J 217 D) (E (J 219 D) D))) (E (J 223 D) (E (J 225 D) D))) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 221 D) D)) (E (J 225 D) D)) D) D) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 181 D) D)) D) D) (E (J 187 D) (E (J 189 D) D))) D) D) (E (J 195 D) (E (J 197 D) D))) D) (E (J 201 D) (E (J 203 D) D))) D) D) (E (J 211 D) (E (J 213 D) D))) D) D) (E (J 223 D) (E (J 225 D) D))) (E (J 227 D) (E (J 229 D) D))) D) D) D) D) (E (J 255 D) (E (J 259 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 259 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk245 : (State.search 55 72 137 3).Closed :=
  checkCertificate_sound cert_chunk245 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk246 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 191 D) D)) (E (J 193 D) (E (J 193 D) D))) D) D) (E (J 201 D) (E (J 201 D) D))) D) D) (E (J 209 D) (E (J 211 D) D))) D) (E (J 215 D) (E (J 217 D) D))) D) D) (E (J 227 D) (E (J 229 D) D))) D) D) (E (J 241 D) (E (J 243 D) D))) (E (J 247 D) (E (J 249 D) D))) D) D) D) D) (E (J 279 D) (E (J 283 D) D))) (E (J 287 D) (E (J 291 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 193 D) D)) (E (J 195 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 211 D) D)) D) (E (J 219 D) D)) D) D) (E (J 231 D) D)) D) D) (E (J 245 D) D)) (E (J 249 D) D)) D) D) D) D) (E (J 283 D) D)) (E (J 293 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk246 : (State.power 55 72 131 1 2).Closed :=
  checkCertificate_sound cert_chunk246 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk247 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 199 D) (E (J 201 D) D))) (E (J 203 D) (E (J 203 D) D))) D) D) (E (J 211 D) (E (J 211 D) D))) D) D) (E (J 219 D) (E (J 221 D) D))) D) (E (J 227 D) (E (J 229 D) D))) D) D) (E (J 241 D) (E (J 243 D) D))) D) D) (E (J 255 D) (E (J 259 D) D))) (E (J 261 D) (E (J 265 D) D))) D) D) D) D) (E (J 299 D) (E (J 303 D) D))) (E (J 309 D) (E (J 313 D) D))) D) D) (E (J 345 D) (E (J 351 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 203 D) D)) (E (J 205 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 223 D) D)) D) (E (J 231 D) D)) D) D) (E (J 243 D) D)) D) D) (E (J 259 D) D)) (E (J 265 D) D)) D) D) D) D) (E (J 305 D) D)) (E (J 315 D) D)) D) D) (E (J 351 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk247 : (State.power 55 72 127 1 2).Closed :=
  checkCertificate_sound cert_chunk247 _ (by decide +kernel)

end OddValuation17
