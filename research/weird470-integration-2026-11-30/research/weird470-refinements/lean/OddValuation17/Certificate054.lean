import OddValuation17.Certificate053

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk432 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 125 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 135 D) D)) D) D) (E (J 153 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 221 D) D)) D) D) (E (J 285 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) D) (E (J 165 D) D)) D) D) D) (E (J 195 D) D)) D) D) (E (J 233 D) D)) D) (E (J 271 D) D)) D) D) (E (J 375 D) D)) (E (J 437 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk432 : (State.search 105125 135876 67 3).Closed :=
  checkCertificate_sound cert_chunk432 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk433 : Certificate := (P (P (P (P (P (P (P (S (State.search 105125 135876 67 3) chunk432) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 351 D) D)) D) (E (J 443 D) D)) D) D) (E (J 817 D) D)) (E (J 1187 D) D)) D) (E (J 72011 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 215 D) D)) (E (J 225 D) D)) D) (E (J 247 D) D)) D) D) D) (E (J 321 D) D)) D) D) (E (J 433 D) D)) D) (E (J 587 D) D)) D) D) (E (J 1477 D) D)) (E (J 3377 D) D))) D)) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 305 D) D)) (E (J 323 D) D)) D) (E (J 365 D) D)) (E (J 393 D) D)) D) (E (J 467 D) D)) D) D) D) (E (J 817 D) D)) D) D) (E (J 2373 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk433 : (State.search 105125 135876 53 3).Closed :=
  checkCertificate_sound cert_chunk433 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk434 : Certificate := (E (P (P (P (P (P (P (S (State.search 3625 4680 43 3) chunk429) (E (J 121 (P (P (P (P (S (State.search 148625 196560 131 2) chunk430) D) (E (J 3361 D) D)) D) D)) (E (J 131 D) D))) D) (E (J 179 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 134125 177840 239 2) chunk431) D) D) (E (J 777 D) D)) D) (E (J 825 D) D)) (E (J 851 D) D)) D) (E (J 913 D) D)) D) D) D) D) D) (E (J 1187 D) D)) D) D) D) D) D) (E (J 1793 D) D)) (E (J 1973 D) D)) D) (E (J 2487 D) D)) (E (J 2873 D) D)) D) D) D) D) (E (J 16567 D) D))) (E (J 205 D) D))) D) D) (E (J 2041 D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P (S (State.search 105125 135876 53 3) chunk433) D) D) (E (J 99 (P (P (P (P (P (P (P D (E (J 815 D) D)) D) (E (J 1107 D) D)) (E (J 1363 D) D)) D) (E (J 2673 D) D)) (E (J 5441 D) D))) D)) D) (E (J 121 D) D)) (E (J 141 D) D)) D) (E (J 225 D) D)) D) D)) (E (J 31 (P (P (P D (E (J 227 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk434 : (State.power 125 156 29 1 3).Closed :=
  checkCertificate_sound cert_chunk434 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk435 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 177 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 183 D) D)) D) (E (J 193 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) D) D) D) D) D) D) (E (J 195 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk435 : (State.search 2875 3744 103 3).Closed :=
  checkCertificate_sound cert_chunk435 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk436 : Certificate := (P (P (P (P (P (P (P (S (State.search 2875 3744 103 3) chunk435) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 151 D) D)) (E (J 155 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 203 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 245 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) D) D) D) D) (E (J 161 D) D)) (E (J 165 D) D)) D) D) (E (J 175 D) D)) D) (E (J 181 D) D)) D) D) D) D) D) D) (E (J 221 D) D)) D) (E (J 239 D) D)) (E (J 249 D) D)) D) (E (J 273 D) D)) (E (J 287 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 165 D) D)) D) D) (E (J 171 D) D)) (E (J 175 D) D)) D) D) D) D) (E (J 191 D) D)) (E (J 195 D) D)) D) D) (E (J 207 D) D)) D) (E (J 219 D) D)) D) D) D) D) D) D) (E (J 277 D) D)) D) (E (J 305 D) D)) (E (J 321 D) D)) D) (E (J 363 D) D)) (E (J 391 D) D)) D) (E (J 465 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk436 : (State.search 2875 3744 89 3).Closed :=
  checkCertificate_sound cert_chunk436 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk437 : Certificate := (P (P (P (P (P (S (State.search 2875 3744 89 3) chunk436) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 225 D) D)) (E (J 231 D) D)) D) D) (E (J 249 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) D) (E (J 357 D) D)) D) (E (J 405 D) D)) (E (J 433 D) D)) D) (E (J 515 D) D)) (E (J 571 D) D)) D) (E (J 741 D) D)) D) D) D) (E (J 2321 D) D)) D)) D)) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 183 D) D)) D) D) (E (J 191 D) D)) D) D) (E (J 199 D) D)) D) (E (J 205 D) D)) D) D) (E (J 215 D) D)) D) D) (E (J 227 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 261 D) D)) (E (J 267 D) D)) D) D) (E (J 293 D) D)) D) (E (J 317 D) D)) D) D) D) D) D) D) (E (J 455 D) D)) D) (E (J 535 D) D)) (E (J 589 D) D)) D) (E (J 747 D) D)) (E (J 869 D) D)) D) (E (J 1341 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk437 : (State.search 2875 3744 79 3).Closed :=
  checkCertificate_sound cert_chunk437 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk438 : Certificate := (P (P (P (P (S (State.search 2875 3744 79 3) chunk437) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) (E (J 203 D) D)) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) D) D) (E (J 223 D) D)) (E (J 227 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 249 D) D)) D) (E (J 259 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 295 D) D)) (E (J 303 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 369 D) D)) D) D) (E (J 421 D) D)) D) (E (J 469 D) D)) D) D) D) D) D) D) (E (J 859 D) D)) D) (E (J 1187 D) D)) (E (J 1487 D) D)) D) (E (J 3199 D) D)) (E (J 8179 D) D))) (E (J 101 D) D))) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 245 D) D)) (E (J 249 D) D)) D) D) (E (J 261 D) D)) D) D) (E (J 275 D) D)) D) (E (J 287 D) D)) D) D) (E (J 307 D) D)) D) D) (E (J 333 D) D)) (E (J 343 D) D)) D) D) D) D) (E (J 411 D) D)) (E (J 431 D) D)) D) D) (E (J 503 D) D)) D) (E (J 571 D) D)) D) D) D) D) D) D) (E (J 1277 D) D)) D) (E (J 2167 D) D)) (E (J 3429 D) D)) D)) (E (J 105 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk438 : (State.search 2875 3744 71 3).Closed :=
  checkCertificate_sound cert_chunk438 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk439 : Certificate := (P (P (S (State.search 2875 3744 71 3) chunk438) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 229 D) D)) D) (E (J 233 D) D)) D) D) D) D) D) (E (J 247 D) D)) D) D) D) D) D) (E (J 265 D) D)) (E (J 269 D) D)) D) (E (J 277 D) D)) (E (J 281 D) D)) D) D) D) D) (E (J 307 D) D)) (E (J 313 D) D)) D) D) (E (J 333 D) D)) D) D) (E (J 357 D) D)) D) (E (J 377 D) D)) D) D) (E (J 413 D) D)) D) D) (E (J 461 D) D)) (E (J 481 D) D)) D) D) D) D) (E (J 625 D) D)) (E (J 669 D) D)) D) D) (E (J 861 D) D)) D) (E (J 1085 D) D)) D) D) D) D) D) D)) (E (J 115 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk439 : (State.search 2875 3744 67 3).Closed :=
  checkCertificate_sound cert_chunk439 _ (by decide +kernel)

end OddValuation17
