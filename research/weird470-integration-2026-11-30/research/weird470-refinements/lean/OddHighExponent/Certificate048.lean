import OddHighExponent.Certificate047

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk384 : Certificate := (P (P (P (P (P (P (P (S (State.search 4085 5280 67 3) chunk383) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 351 D) D)) D) (E (J 447 D) D)) D) D) (E (J 825 D) D)) (E (J 1203 D) D)) D) (E (J 476423 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 249 D) D)) D) D) D) (E (J 323 D) D)) D) D) (E (J 435 D) D)) D) (E (J 591 D) D)) D) D) (E (J 1503 D) D)) (E (J 3517 D) D))) D)) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 165 D) D)) D) D) (E (J 173 D) D)) (E (J 175 D) D)) D) D) D) D) (E (J 191 D) D)) (E (J 195 D) D)) D) D) (E (J 209 D) D)) D) (E (J 219 D) D)) D) D) D) D) D) D) (E (J 279 D) D)) D) (E (J 307 D) D)) (E (J 323 D) D)) D) (E (J 367 D) D)) (E (J 395 D) D)) D) (E (J 469 D) D)) D) D) D) (E (J 825 D) D)) D) D) (E (J 2443 D) D)) D)) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk384 : (State.search 4085 5280 53 3).Closed :=
  checkCertificate_sound cert_chunk384 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk385 : Certificate := (P (P (P (P (S (State.search 95 120 51 4) chunk381) D) (E (P (P (P (P (P (P (S (State.search 4465 5760 61 3) chunk382) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 199 D) D)) D) D) (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) (E (J 383 D) D)) (E (J 449 D) D)) D) (E (J 719 D) D)) D) D)) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 141 D) D)) D) D) (E (J 149 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 317 D) D)) D) D) (E (J 425 D) D)) D) (E (J 573 D) D)) D) D) (E (J 1397 D) D)) (E (J 2981 D) D))) (E (J 71 D) D))) D) D) (E (P (P (P (P D D) (E (J 71 D) D)) D) D) D))) D) (E (P (P (P (P (S (State.search 4085 5280 53 3) chunk384) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 201 D) D)) D) (E (J 205 D) D)) (E (J 207 D) D)) D) D) D) D) (E (J 221 D) D)) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 247 D) D)) D) (E (J 255 D) D)) D) D) (E (J 271 D) D)) D) D) (E (J 291 D) D)) (E (J 299 D) D)) D) D) D) D) (E (J 349 D) D)) (E (J 363 D) D)) D) D) (E (J 413 D) D)) D) (E (J 457 D) D)) D) D) D) D) D) D) (E (J 823 D) D)) D) (E (J 1121 D) D)) (E (J 1385 D) D)) D) (E (J 2759 D) D)) (E (J 5813 D) D))) (E (J 103 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 103 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk385 : (State.search 95 120 43 4).Closed :=
  checkCertificate_sound cert_chunk385 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk386 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 147 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 161 D) D)) D) D) (E (J 185 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 227 D) D)) D) (E (J 263 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 207 D) D)) D) D) (E (J 249 D) D)) D) (E (J 293 D) D)) D) D) (E (J 421 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk386 : (State.search 3895 5040 71 3).Closed :=
  checkCertificate_sound cert_chunk386 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk387 : Certificate := (P (P (P (P (P (P (S (State.search 3895 5040 71 3) chunk386) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 315 D) D)) D) (E (J 387 D) D)) D) D) (E (J 645 D) D)) (E (J 855 D) D)) D) D)) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 153 D) D)) (E (J 155 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 203 D) D)) D) (E (J 217 (P D D)) D)) (E (J 227 D) D)) D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 289 D) D)) D) D) D) (E (J 393 D) D)) D) D) (E (J 577 D) D)) D) (E (J 885 D) D)) D) D) (E (J 9661 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 343 D) D)) D) D) D) (E (J 503 D) D)) D) D) (E (J 843 D) D)) D) (E (J 1713 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk387 : (State.search 3895 5040 59 3).Closed :=
  checkCertificate_sound cert_chunk387 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk388 : Certificate := (P (P (P (P (P (P (S (State.search 3895 5040 59 3) chunk387) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 243 D) D)) (E (J 249 D) D)) D) D) (E (J 271 D) D)) D) (E (J 291 D) D)) D) D) D) D) D) D) (E (J 405 D) D)) D) (E (J 465 D) D)) (E (J 505 D) D)) D) (E (J 619 D) D)) (E (J 701 D) D)) D) (E (J 979 D) D)) D) D) D) (E (J 9593 D) D))) (E (J 91 D) D))) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 225 D) D)) D) D) D) D) D) (E (J 239 D) D)) D) D) D) D) D) (E (J 255 D) D)) (E (J 259 D) D)) D) (E (J 267 D) D)) (E (J 271 D) D)) D) D) D) D) (E (J 293 D) D)) (E (J 299 D) D)) D) D) (E (J 317 D) D)) D) D) (E (J 339 D) D)) D) (E (J 357 D) D)) D) D) (E (J 389 D) D)) D) D) (E (J 431 D) D)) (E (J 449 D) D)) D) D) D) D) (E (J 571 D) D)) (E (J 607 D) D)) D) D) (E (J 761 D) D)) D) (E (J 931 D) D)) D) D) D) D) D) D) (E (J 9467 D) D))) (E (J 117 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk388 : (State.search 3895 5040 47 3).Closed :=
  checkCertificate_sound cert_chunk388 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk389 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 111 D) D)) D)) D) (E (P (P (P (P D D) (E (J 115 D) D)) (E (J 119 D) D)) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 351 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk389 : (State.search 3515 4560 79 3).Closed :=
  checkCertificate_sound cert_chunk389 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk390 : Certificate := (P (P (P (P (P (P (S (State.search 3515 4560 79 3) chunk389) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 161 D) D)) D) (E (J 167 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 241 D) D)) (E (J 253 D) D)) D) (E (J 283 D) D)) D) D) D) (E (J 381 D) D)) D) D) (E (J 549 D) D)) D) (E (J 823 D) D)) D) D) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 163 D) D)) D) D) (E (J 171 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 217 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 267 D) D)) (E (J 281 D) D)) D) (E (J 317 D) D)) D) D) D) (E (J 447 D) D)) D) D) (E (J 695 D) D)) D) (E (J 1199 D) D)) D) D)) D)) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) D) D) (E (J 185 D) D)) (E (J 187 D) D)) D) D) (E (J 201 D) D)) D) (E (J 211 D) D)) D) D) D) D) D) D) (E (J 265 D) D)) D) (E (J 289 D) D)) (E (J 305 D) D)) D) (E (J 341 D) D)) (E (J 365 D) D)) D) (E (J 429 D) D)) D) D) D) (E (J 709 D) D)) D) D) (E (J 1645 D) D)) D) (E (J 195741 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk390 : (State.search 3515 4560 67 3).Closed :=
  checkCertificate_sound cert_chunk390 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk391 : Certificate := (P (P (P (P (S (State.search 3515 4560 67 3) chunk390) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) (E (J 225 D) D)) D) D) D) D) (E (J 251 D) D)) (E (J 259 D) D)) D) D) (E (J 283 D) D)) D) (E (J 303 D) D)) D) D) D) D) D) D) (E (J 429 D) D)) D) (E (J 499 D) D)) (E (J 545 D) D)) D) (E (J 677 D) D)) (E (J 777 D) D)) D) (E (J 1133 D) D)) D) D) D)) D)) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 197 D) D)) (E (J 199 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 215 D) D)) D) (E (J 223 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 251 D) D)) (E (J 255 D) D)) D) D) D) D) (E (J 291 D) D)) (E (J 301 D) D)) D) D) (E (J 335 D) D)) D) (E (J 363 D) D)) D) D) D) D) D) D) (E (J 561 D) D)) D) (E (J 685 D) D)) (E (J 775 D) D)) D) (E (J 1075 D) D)) (E (J 1351 D) D)) D) (E (J 2981 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk391 : (State.search 3515 4560 59 3).Closed :=
  checkCertificate_sound cert_chunk391 _ (by decide +kernel)

end OddHighExponent
