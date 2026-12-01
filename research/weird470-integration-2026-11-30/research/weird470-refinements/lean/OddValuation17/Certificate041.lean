import OddValuation17.Certificate040

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk328 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) (E (J 103 D) D))) D) D) D) (E (J 113 D) (E (J 115 D) D))) D) D) (E (J 125 D) (E (J 127 D) D))) D) (E (J 135 D) (E (J 137 D) D))) D) D) (E (J 157 D) (E (J 161 D) D))) (E (J 167 D) (E (J 173 D) D))) D) (E (J 193 D) (E (J 201 D) D))) D) D) (E (J 269 D) (E (J 289 D) D))) (E (J 315 D) (E (J 345 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) (E (J 177 D) D)) D) (E (J 207 D) D)) D) D) (E (J 297 D) D)) (E (J 355 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk328 : (State.power 725 930 53 1 2).Closed :=
  checkCertificate_sound cert_chunk328 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk329 : Certificate := (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 115 D) D))) D) (E (J 117 D) (E (J 119 D) D))) (E (J 119 D) (E (J 121 D) D))) D) (E (J 125 D) (E (J 127 D) D))) (E (J 129 D) (E (J 129 D) D))) D) (E (J 135 D) (E (J 137 D) D))) D) D) D) (E (J 155 D) (E (J 157 D) D))) D) D) (E (J 177 D) (E (J 181 D) D))) D) (E (J 199 D) (E (J 205 D) D))) D) D) (E (J 249 D) (E (J 261 D) D))) (E (J 275 D) (E (J 291 D) D))) D) (E (J 357 D) (E (J 387 D) D))) D) D) (E (J 737 D) (E (J 917 D) D))) (E (J 1237 D) (E (J 1901 D) D))) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 191 D) D)) D) (E (J 217 D) D)) D) D) (E (J 279 D) D)) (E (J 313 D) D)) D) (E (J 423 D) D)) D) D) (E (J 1095 D) D)) (E (J 2735 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk329 : (State.power 725 930 47 1 2).Closed :=
  checkCertificate_sound cert_chunk329 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk330 : Certificate := (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) D) D) (E (J 145 D) (E (J 147 D) D))) D) (E (J 153 D) (E (J 155 D) D))) (E (J 157 D) (E (J 159 D) D))) D) (E (J 165 D) (E (J 169 D) D))) (E (J 171 D) (E (J 175 D) D))) D) (E (J 183 D) (E (J 187 D) D))) D) D) D) (E (J 221 D) (E (J 227 D) D))) D) D) (E (J 269 D) (E (J 281 D) D))) D) (E (J 321 D) (E (J 339 D) D))) D) D) (E (J 481 D) (E (J 529 D) D))) (E (J 591 D) (E (J 667 D) D))) D) (E (J 1157 D) (E (J 1549 D) D))) D)) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 315 D) D)) D) (E (J 389 D) D)) D) D) (E (J 647 D) D)) (E (J 857 D) D)) D) (E (J 2975 D) D))) (E (J 65 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk330 : (State.power 725 930 43 1 2).Closed :=
  checkCertificate_sound cert_chunk330 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk331 : Certificate := (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 173 D) (E (J 175 D) D))) D) (E (J 183 D) (E (J 187 D) D))) (E (J 189 D) (E (J 193 D) D))) D) (E (J 203 D) (E (J 207 D) D))) (E (J 211 D) (E (J 215 D) D))) D) (E (J 231 D) (E (J 237 D) D))) D) D) D) (E (J 293 D) (E (J 305 D) D))) D) D) (E (J 385 D) (E (J 407 D) D))) D) (E (J 501 D) (E (J 545 D) D))) D) D) (E (J 1035 D) (E (J 1281 D) D))) (E (J 1707 D) (E (J 2565 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) (E (J 193 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 231 D) D)) (E (J 241 D) D)) D) (E (J 267 D) D)) D) D) D) (E (J 355 D) D)) D) D) (E (J 495 D) D)) D) (E (J 707 D) D)) D) D) (E (J 2595 D) D)) (E (J 208167 D) D))) (E (J 71 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk331 : (State.power 725 930 41 1 2).Closed :=
  checkCertificate_sound cert_chunk331 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk332 : Certificate := (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) (E (J 187 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) (E (J 227 D) D)) D) (E (J 241 D) (E (J 243 D) D))) D) D) D) D) D) D) (E (J 313 D) (E (J 321 D) D))) D) (E (J 349 D) (E (J 359 D) D))) (E (J 371 D) (E (J 383 D) D))) D) (E (J 427 D) (E (J 445 D) D))) (E (J 465 D) (E (J 487 D) D))) D) (E (J 573 D) (E (J 609 D) D))) D) D) D) (E (J 1207 D) (E (J 1423 D) D))) D) D) (E (J 40467 D) D))) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) (E (J 193 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 243 D) D)) (E (J 249 D) D)) D) D) (E (J 271 D) D)) D) (E (J 289 D) D)) D) D) D) D) D) D) (E (J 403 D) D)) D) (E (J 463 D) D)) (E (J 503 D) D)) D) (E (J 613 D) D)) (E (J 695 D) D)) D) (E (J 967 D) D)) D) D) D) (E (J 8575 D) D))) (E (J 87 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk332 : (State.power 725 930 37 1 2).Closed :=
  checkCertificate_sound cert_chunk332 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk333 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 295 D) D)) (E (J 297 D) D)) D) (E (J 301 D) D)) D) D) (E (J 309 D) D)) (E (J 311 D) D)) D) D) (E (J 319 D) D)) D) D) (E (J 329 D) D)) D) D) (E (J 339 D) D)) D) D) D) D) (E (J 359 D) D)) (E (J 363 D) D)) D) D) (E (J 379 D) D)) D) (E (J 389 D) D)) (E (J 395 D) D)) D) (E (J 409 D) D)) D) D) D) D) D) (E (J 455 D) D)) D) D) D) D) D) (E (J 523 D) D)) (E (J 537 D) D)) D) (E (J 571 D) D)) (E (J 589 D) D)) D) D) D) D) (E (J 709 D) D)) (E (J 741 D) D)) D) D) (E (J 863 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk333 : (State.search 22475 29760 173 2).Closed :=
  checkCertificate_sound cert_chunk333 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk334 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 725 930 61 3) chunk327) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) (E (J 95 D) D))) D) D) (E (J 101 D) (E (J 103 D) D))) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 121 D) (E (J 123 D) D))) (E (J 127 D) (E (J 129 D) D))) D) (E (J 141 D) (E (J 145 D) D))) D) D) (E (J 179 D) (E (J 187 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 187 D) D)) D))) D) D) (S (State.power 725 930 53 1 2) chunk328)) D) D) (S (State.power 725 930 47 1 2) chunk329)) D) (S (State.power 725 930 43 1 2) chunk330)) (S (State.power 725 930 41 1 2) chunk331)) D) (S (State.power 725 930 37 1 2) chunk332)) D) D) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 22475 29760 173 2) chunk333) D) D) (E (J 1051 D) D)) D) (E (J 1243 D) D)) D) D) (E (J 1751 D) D)) D) D) (E (J 3127 D) D)) (E (J 4319 D) D)) D) D)) (E (J 167 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 843 D) D)) D) D) D) D) D) (E (J 1111 D) D)) (E (J 1177 D) D)) D) (E (J 1341 D) D)) (E (J 1447 D) D)) D) D) D) D) (E (J 2479 D) D)) (E (J 2925 D) D)) D) D) (E (J 6703 D) D)) D) D)) (E (J 169 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk334 : (State.search 725 930 31 3).Closed :=
  checkCertificate_sound cert_chunk334 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk335 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 169 D) D)) D) D) (E (J 225 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk335 : (State.search 21025 27001 59 3).Closed :=
  checkCertificate_sound cert_chunk335 _ (by decide +kernel)

end OddValuation17
