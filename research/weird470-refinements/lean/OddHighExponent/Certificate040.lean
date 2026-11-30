import OddHighExponent.Certificate039

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk320 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 127 D) D)) D) D) (E (J 145 D) D)) (E (J 153 D) D)) D) (E (J 177 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 125 D) D)) D) (E (J 135 D) D)) D) D) (E (J 157 D) D)) (E (J 167 D) D)) D) (E (J 195 D) D)) D) D) (E (J 273 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 165 D) D)) D) (E (J 183 D) D)) D) D) (E (J 225 D) D)) (E (J 247 D) D)) D) (E (J 309 D) D)) D) D) (E (J 561 D) D)) (E (J 809 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk320 : (State.search 19159 24624 53 3).Closed :=
  checkCertificate_sound cert_chunk320 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk321 : Certificate := (P (P (P (P (P (P (S (State.search 19159 24624 53 3) chunk320) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 221 D) D)) D) D) (E (J 269 D) D)) D) (E (J 321 D) D)) D) D) (E (J 481 D) D)) (E (J 591 D) D)) D) (E (J 1157 D) D)) D)) D)) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 155 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 203 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 287 D) D)) D) D) D) (E (J 389 D) D)) D) D) (E (J 565 D) D)) D) (E (J 859 D) D)) D) D) (E (J 7251 D) D))) D)) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 183 D) D)) (E (J 185 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 299 D) D)) D) (E (J 335 D) D)) (E (J 359 D) D)) D) (E (J 419 D) D)) D) D) D) (E (J 683 D) D)) D) D) (E (J 1517 D) D)) D) (E (J 17623 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk321 : (State.search 19159 24624 41 3).Closed :=
  checkCertificate_sound cert_chunk321 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk322 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 111 D) D)) D) D)) (E (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 205 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 289 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 241 D) D)) D) D) D) (E (J 311 D) D)) D) D) (E (J 413 D) D)) D) (E (J 551 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk322 : (State.search 15827 20520 73 3).Closed :=
  checkCertificate_sound cert_chunk322 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk323 : Certificate := (P (P (P (P (P (P (P (S (State.search 15827 20520 73 3) chunk322) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 161 D) D)) D) D) D) D) D) D) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 211 D) D)) D) (E (J 229 D) D)) (E (J 239 D) D)) D) (E (J 265 D) D)) D) D) D) (E (J 351 D) D)) D) D) (E (J 491 D) D)) D) (E (J 697 D) D)) D) D) (E (J 2453 D) D)) D)) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 247 D) D)) (E (J 257 D) D)) D) (E (J 283 D) D)) (E (J 299 D) D)) D) (E (J 341 D) D)) D) D) D) (E (J 497 D) D)) D) D) (E (J 827 D) D)) D) (E (J 1651 D) D)) D)) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 223 D) D)) D) D) (E (J 241 D) D)) D) (E (J 257 D) D)) D) D) D) D) D) D) (E (J 341 D) D)) D) (E (J 383 D) D)) (E (J 409 D) D)) D) (E (J 481 D) D)) (E (J 529 D) D)) D) (E (J 675 D) D)) D) D) D) (E (J 1767 D) D)) D) D)) D)) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 249 D) D)) (E (J 255 D) D)) D) D) (E (J 279 D) D)) D) (E (J 299 D) D)) D) D) D) D) D) D) (E (J 419 D) D)) D) (E (J 485 D) D)) (E (J 529 D) D)) D) (E (J 653 D) D)) (E (J 745 D) D)) D) (E (J 1069 D) D)) D) D) D) (E (J 52691 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk323 : (State.search 15827 20520 59 3).Closed :=
  checkCertificate_sound cert_chunk323 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk324 : Certificate := (P (P (P (P (P (S (State.search 833 1026 29 4) chunk319) D) D) (E (J 25 (P (P (P (P (P (P (P (S (State.search 19159 24624 41 3) chunk321) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 289 D) D)) (E (J 295 D) D)) D) D) D) D) (E (J 345 D) D)) (E (J 357 D) D)) D) D) (E (J 405 D) D)) D) (E (J 449 D) D)) D) D) D) D) D) D) (E (J 797 D) D)) D) (E (J 1073 D) D)) (E (J 1311 D) D)) D) (E (J 2481 D) D)) (E (J 4705 D) D)) D)) (E (J 105 D) D))) D) D) (E (J 199 D) (E (J 249 D) D))) (E (J 351 D) (E (J 593 D) D))) D)) (E (J 27 (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) (E (J 91 D) D)) D) (E (J 119 D) D)) D) D) (E (J 313 D) D)) (E (J 977 D) D))) D))) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 15827 20520 59 3) chunk323) D) D) (E (J 105 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 467 D) D)) (E (J 491 D) D)) D) D) (E (J 587 D) D)) D) (E (J 683 D) D)) D) D) D) D) D) D) (E (J 2013 D) D)) D) (E (J 5721 D) D)) (E (J 205279 D) D))) D)) D) D) (E (J 143 (P (P (P D (E (J 3891 D) D)) D) D)) D)) D) (E (J 199 D) D)) (E (J 255 D) (E (J 299 D) D))) D) (E (J 749 D) (E (J 1611 D) D)))) (E (J 37 (P (P (P (P (P (P (P D D) D) (E (J 231 D) D)) D) (E (J 419 D) D)) (E (J 783 D) D)) D)) (E (J 39 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk324 : (State.search 833 1026 19 4).Closed :=
  checkCertificate_sound cert_chunk324 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk325 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D)) D) D) (E (P D D) D))) (E (P D (E (P (P D D) D) D)) D))) D) D) (E (P (P (S (State.search 1127 1368 29 4) chunk311) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (J 105 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 117 D) D)) (E (J 135 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P D D) (E (J 291 D) D)) (E (J 427 D) D)) D)) D)) D)) D) D) D))) D) (S (State.power 49 57 19 1 4) chunk316)) (E (S (State.search 833 1026 19 4) chunk324) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P (P D (E (J 187 D) D)) D) D)) (E (P (P (P D (E (J 237 D) D)) D) (E (J 439 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 45 (P (P D D) (E (J 4193 D) D))) D)) (E (J 49 (P D D)) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) (E (J 95 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) D) (E (J 93 D) D)) (E (J 105 D) D)) D) (E (J 145 D) D)) D) D) (E (J 579 D) D))) D)) D) (E (J 39 (P (P (P (P (P (P (P D (E (J 163 D) D)) D) D) (E (J 269 D) D)) D) (E (J 571 D) D)) (E (J 1563 D) D))) (E (J 43 D) D))) (E (P (P D D) (E (J 39 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk325 : (State.search 49 57 17 5).Closed :=
  checkCertificate_sound cert_chunk325 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk326 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 121 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 259 D) D)) D) D) D)) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 175 D) D)) D) D) (E (J 213 D) D)) (E (J 231 D) D)) D) (E (J 287 D) D)) D) D) (E (J 489 D) D)) (E (J 669 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk326 : (State.search 27391 35112 47 3).Closed :=
  checkCertificate_sound cert_chunk326 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk327 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 133 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 303 D) D)) (E (J 363 D) D)) D) D) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 165 D) D)) D) D) (E (J 191 D) D)) D) (E (J 217 D) D)) D) D) (E (J 279 D) D)) (E (J 311 D) D)) D) (E (J 421 D) D)) D) D) (E (J 1073 D) D)) (E (J 2597 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk327 : (State.search 26117 33516 47 3).Closed :=
  checkCertificate_sound cert_chunk327 _ (by decide +kernel)

end OddHighExponent
