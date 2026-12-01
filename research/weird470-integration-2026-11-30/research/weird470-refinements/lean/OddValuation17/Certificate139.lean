import OddValuation17.Certificate138

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1112 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 407 D) D)) D) D) (E (J 417 D) D)) D) D) D) D) D) D) (E (J 441 D) D)) D) (E (J 449 D) D)) (E (J 453 D) D)) D) (E (J 463 D) D)) D) D) D) D) D) D) (E (J 499 D) D)) D) D) D) D) (E (J 529 D) D)) (E (J 537 D) D)) D) (E (J 553 D) D)) D) D) (E (J 577 D) D)) (E (J 587 D) D)) D) D) (E (J 617 D) D)) D) D) (E (J 653 D) D)) D) D) (E (J 695 D) D)) D) D) D) D) (E (J 785 D) D)) (E (J 807 D) D)) D) D) (E (J 885 D) D)) D) (E (J 947 D) D)) (E (J 983 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1112 : (State.search 184705 244944 227 2).Closed :=
  checkCertificate_sound cert_chunk1112 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1113 : Certificate := (P (P (P (P (P (P (P (S (State.search 3485 4536 61 3) chunk1110) (E (J 135 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 205615 272160 159 2) chunk1111) (E (J 1055 D) D)) D) D) (E (J 1435 D) D)) (E (J 1643 D) D)) D) D) D) D) (E (J 7755 D) D)) (E (J 40517 D) D))) (E (J 141 D) D))) D) D) (E (J 183 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 184705 244944 227 2) chunk1112) D) (E (J 1065 D) D)) D) D) D) D) D) (E (J 1461 D) D)) D) D) D) D) D) (E (J 2501 D) D)) (E (J 2863 D) D)) D) (E (J 4091 D) D)) (E (J 5249 D) D)) D) D) D)) (E (J 197 D) D))) D) D) (E (J 327 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 3709 D) D)) D) D) (E (J 4499 D) D)) D) (E (J 5265 D) D)) (E (J 5765 D) D)) D) D) D) D) (E (J 11339 D) D)) D) D) (E (J 28939 D) D)) D)) (E (J 381 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1113 : (State.search 3485 4536 47 3).Closed :=
  checkCertificate_sound cert_chunk1113 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1114 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 141 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 153 D) D)) (E (J 155 D) D)) D) D) (E (J 163 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 163 D) D)) (E (J 165 D) D)) D) D) D) D) (E (J 179 D) D)) (E (J 183 D) D)) D) D) (E (J 195 D) D)) D) (E (J 205 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 165 D) D)) D) D) (E (J 171 D) D)) (E (J 175 D) D)) D) D) D) D) (E (J 191 D) D)) (E (J 195 D) D)) D) D) (E (J 207 D) D)) D) (E (J 219 D) D)) D) D) D) D) D) D) (E (J 277 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1114 : (State.search 3145 4104 109 3).Closed :=
  checkCertificate_sound cert_chunk1114 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1115 : Certificate := (P (P (P (S (State.search 3145 4104 109 3) chunk1114) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 169 D) D)) D) D) (E (J 177 D) D)) (E (J 179 D) D)) D) D) D) D) (E (J 197 D) D)) (E (J 201 D) D)) D) D) (E (J 215 D) D)) D) (E (J 227 D) D)) D) D) D) D) D) D) (E (J 291 D) D)) D) (E (J 323 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) (E (J 233 D) D)) D) (E (J 247 D) D)) D) D) D) D) D) D) (E (J 327 D) D)) D) (E (J 365 D) D)) (E (J 389 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1115 : (State.search 3145 4104 103 3).Closed :=
  checkCertificate_sound cert_chunk1115 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1116 : Certificate := (P (P (P (S (State.search 3145 4104 103 3) chunk1115) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 175 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) (E (J 199 D) D)) D) D) D) D) (E (J 221 D) D)) (E (J 227 D) D)) D) D) (E (J 245 D) D)) D) (E (J 261 D) D)) D) D) D) D) D) D) (E (J 347 D) D)) D) (E (J 391 D) D)) (E (J 419 D) D)) D) (E (J 495 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 243 D) D)) (E (J 249 D) D)) D) D) (E (J 271 D) D)) D) (E (J 291 D) D)) D) D) D) D) D) D) (E (J 405 D) D)) D) (E (J 465 D) D)) (E (J 505 D) D)) D) (E (J 619 D) D)) (E (J 701 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1116 : (State.search 3145 4104 97 3).Closed :=
  checkCertificate_sound cert_chunk1116 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1117 : Certificate := (P (P (P (P (P (P (P (S (State.search 3145 4104 97 3) chunk1116) D) D) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) D) D) D) D) (E (J 205 D) D)) (E (J 209 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 227 D) D)) D) (E (J 235 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 265 D) D)) (E (J 271 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 323 D) D)) D) D) (E (J 363 D) D)) D) (E (J 397 D) D)) D) D) D) D) D) D) (E (J 645 D) D)) D) (E (J 813 D) D)) (E (J 945 D) D)) D) (E (J 1431 D) D)) (E (J 1967 D) D)) D) (E (J 9609 D) D))) D)) D) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 219 D) D)) (E (J 221 (P D (E D D))) D)) D) (E (J 227 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 279 D) D)) D) (E (J 291 D) D)) D) D) (E (J 311 D) D)) D) D) (E (J 337 D) D)) (E (J 349 D) D)) D) D) D) D) (E (J 419 D) D)) (E (J 437 D) D)) D) D) (E (J 511 D) D)) D) (E (J 583 D) D)) D) D) D) D) D) D) (E (J 1339 D) D)) D) (E (J 2351 D) D)) (E (J 3917 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1117 : (State.search 3145 4104 83 3).Closed :=
  checkCertificate_sound cert_chunk1117 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1118 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 253 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 265 D) D)) D) D) (E (J 273 D) D)) D) (E (J 279 D) D)) (E (J 283 D) D)) D) (E (J 289 D) D)) D) D) D) D) D) (E (J 311 D) D)) D) D) D) D) D) (E (J 343 D) D)) (E (J 349 D) D)) D) (E (J 361 D) D)) (E (J 369 D) D)) D) D) D) D) (E (J 413 D) D)) (E (J 423 D) D)) D) D) (E (J 461 D) D)) D) D) (E (J 511 D) D)) D) (E (J 551 D) D)) D) D) (E (J 633 D) D)) D) D) (E (J 753 D) D)) (E (J 807 D) D)) D) D) D) D) (E (J 1315 D) D)) (E (J 1525 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1118 : (State.search 229585 303696 137 2).Closed :=
  checkCertificate_sound cert_chunk1118 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1119 : Certificate := (P (P (P (P (P (S (State.search 3145 4104 83 3) chunk1117) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 253 D) D)) (E (J 257 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 335 D) D)) D) (E (J 351 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 425 D) D)) (E (J 441 D) D)) D) D) D) D) (E (J 559 D) D)) (E (J 593 D) D)) D) D) (E (J 739 D) D)) D) (E (J 899 D) D)) D) D) D) D) D) D) (E (J 6923 D) D))) D)) D) D) (E (J 125 (P (P (P (P (P (S (State.search 229585 303696 137 2) chunk1118) D) D) (E (J 3089 D) D)) D) (E (J 11759 D) D))) (E (J 127 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1119 : (State.search 3145 4104 73 3).Closed :=
  checkCertificate_sound cert_chunk1119 _ (by decide +kernel)

end OddValuation17
