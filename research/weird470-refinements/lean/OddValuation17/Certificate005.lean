import OddValuation17.Certificate004

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk40 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) (E (J 201 D) D))) (E (J 203 D) (E (J 203 D) D))) D) (E (J 207 D) (E (J 209 D) D))) (E (J 209 D) (E (J 211 D) D))) D) D) D) D) (E (J 223 D) (E (J 225 D) D))) (E (J 227 D) (E (J 227 D) D))) D) D) (E (J 237 D) (E (J 239 D) D))) D) D) (E (J 249 D) (E (J 251 D) D))) D) (E (J 259 D) (E (J 261 D) D))) D) D) (E (J 275 D) (E (J 277 D) D))) D) D) (E (J 295 D) (E (J 299 D) D))) (E (J 303 D) (E (J 307 D) D))) D) D) D) D) (E (J 355 D) (E (J 361 D) D))) (E (J 369 D) (E (J 377 D) D))) D) D) (E (J 421 D) (E (J 431 D) D))) D) (E (J 467 D) (E (J 481 D) D))) D) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk40 : (State.search 1309 1728 117 2).Closed :=
  checkCertificate_sound cert_chunk40 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk41 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 301 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 315 D) D)) D) (E (J 321 D) D)) D) D) (E (J 329 D) D)) (E (J 331 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 353 D) D)) D) D) (E (J 365 D) D)) D) D) D) D) (E (J 387 D) D)) (E (J 393 D) D)) D) D) (E (J 411 D) D)) D) (E (J 423 D) D)) (E (J 431 D) D)) D) (E (J 445 D) D)) D) D) D) D) D) (E (J 501 D) D)) D) D) D) D) D) (E (J 585 D) D)) (E (J 603 D) D)) D) (E (J 645 D) D)) (E (J 667 D) D)) D) D) D) D) (E (J 827 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk41 : (State.search 22253 29472 181 2).Closed :=
  checkCertificate_sound cert_chunk41 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk42 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 351 D) D)) (E (J 355 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 377 D) D)) D) D) (E (J 391 D) D)) D) D) D) D) (E (J 419 D) D)) (E (J 425 D) D)) D) D) (E (J 445 D) D)) D) (E (J 461 D) D)) (E (J 469 D) D)) D) (E (J 487 D) D)) D) D) D) D) D) (E (J 555 D) D)) D) D) D) D) D) (E (J 659 D) D)) (E (J 683 D) D)) D) (E (J 735 D) D)) (E (J 765 D) D)) D) D) D) D) (E (J 983 D) D)) (E (J 1045 D) D)) D) D) (E (J 1311 D) D)) D) D) (E (J 1797 D) D)) D) (E (J 2435 D) D)) D) D) (E (J 5635 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk42 : (State.search 378301 501120 157 2).Closed :=
  checkCertificate_sound cert_chunk42 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk43 : Certificate := (P (P (P (P (P (P D (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P D (E (J 55 D) (E (J 57 D) D))) D) D) (E (J 63 D) (E (J 65 D) D))) D) (E (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) (E (P (P D (E (J 67 D) D)) D) D)))) (E (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 83 D) (E (J 83 D) D)))) (E (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) (E (J 75 D) D))) D) (E (J 83 D) (E (J 87 D) D))) (E (P (P (P (P D D) (E (J 71 D) D)) D) (E (J 83 D) D)) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 83 D) (E (J 87 D) D))) D) (E (J 101 D) (E (J 105 D) (E (J 105 D) D)))) (E (J 113 D) (E (J 121 D) (E (J 121 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) (E (J 93 D) D))) D) (E (J 107 D) (E (J 115 D) D))) (E (J 123 D) (E (J 133 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) (E (J 123 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk43 : (State.search 847 1064 37 3).Closed :=
  checkCertificate_sound cert_chunk43 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk44 : Certificate := (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 73 D) D))) D) (E (J 77 D) (E (J 77 D) D))) D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 147 D) (E (J 157 D) (E (J 157 D) D)))) D) (E (J 205 D) (E (J 231 D) (E (J 231 D) D)))) (E (J 267 D) (E (J 315 D) (E (J 317 D) D)))) D) (E (J 851 D) (E (J 2153 D) (E (J 2247 D) D))))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) (E (J 127 D) D))) D) D) (E (J 173 D) (E (J 187 D) D))) D) (E (J 259 D) (E (J 301 D) D))) (E (J 365 D) (E (J 463 D) D))) D) (E (J 5965 D) D))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 261 D) D)) (E (J 369 D) D)) D) (E (J 7401 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk44 : (State.power 847 1064 31 1 2).Closed :=
  checkCertificate_sound cert_chunk44 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk45 : Certificate := (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 105 D) (E (J 109 D) D))) (E (J 113 D) (E (J 115 D) D))) D) D) (E (J 143 D) (E (J 149 D) D))) D) D) (E (J 215 D) (E (J 237 D) (E (J 239 D) D)))) D) (E (J 369 D) (E (J 459 D) (E (J 463 D) D)))) (E (J 627 D) (E (J 987 D) (E (J 1001 D) D)))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) (E (J 181 D) D))) D) D) (E (J 287 D) (E (J 327 D) D))) D) (E (J 643 D) (E (J 977 D) D))) (E (J 2251 D) D))) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 289 D) D)) D) (E (J 661 D) D)) (E (J 2471 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk45 : (State.power 847 1064 29 1 2).Closed :=
  checkCertificate_sound cert_chunk45 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk46 : Certificate := (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) (E (J 123 D) D))) D) (E (J 127 D) (E (J 127 D) D))) (E (J 129 D) (E (J 131 D) D))) D) (E (J 135 D) (E (J 137 D) D))) (E (J 139 D) (E (J 141 D) D))) D) (E (J 147 D) (E (J 149 D) D))) D) D) D) (E (J 171 D) (E (J 173 D) D))) D) D) (E (J 197 D) (E (J 203 D) D))) D) (E (J 225 D) (E (J 233 D) D))) D) D) (E (J 291 D) (E (J 307 D) D))) (E (J 327 D) (E (J 351 D) D))) D) (E (J 451 D) (E (J 501 D) D))) D) D) (E (J 1295 D) (E (J 1969 D) D))) (E (J 4437 D) D))) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 247 D) D)) D) D) (E (J 307 D) D)) D) (E (J 377 D) D)) D) D) (E (J 617 D) D)) (E (J 809 D) D)) D) (E (J 2453 D) D))) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 251 D) D)) D) D) (E (J 315 D) D)) D) (E (J 389 D) D)) D) D) (E (J 649 D) D)) (E (J 863 D) D)) D) (E (J 3041 D) D))) (E (J 65 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk46 : (State.power 847 1064 23 1 2).Closed :=
  checkCertificate_sound cert_chunk46 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk47 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) D) D) (E (J 249 D) D)) D) (E (J 253 D) D)) (E (J 255 D) D)) D) (E (J 261 D) D)) D) D) D) D) D) (E (J 279 D) D)) D) D) D) D) D) (E (J 303 D) D)) (E (J 309 D) D)) D) (E (J 319 D) D)) (E (J 325 D) D)) D) D) D) D) (E (J 359 D) D)) (E (J 367 D) D)) D) D) (E (J 393 D) D)) D) D) (E (J 429 D) D)) D) (E (J 457 D) D)) D) D) (E (J 513 D) D)) D) D) (E (J 589 D) D)) (E (J 621 D) D)) D) D) D) D) (E (J 885 D) (E (J 927 D) D))) (E (J 975 D) (E (J 1027 D) D))) D) D) (E (J 1439 D) (E (J 1571 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk47 : (State.search 16093 21280 131 2).Closed :=
  checkCertificate_sound cert_chunk47 _ (by decide +kernel)

end OddValuation17
