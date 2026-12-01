import OddValuation17.Certificate022

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk184 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) (E (J 87 D) D))) D) D) (E (J 95 D) (E (J 97 D) (E (J 97 D) D)))) (E (J 99 D) (E (J 101 D) (E (J 101 D) D)))) D) (E (J 107 D) (E (J 109 D) (E (J 109 D) D)))) D) D) (E (J 127 D) (E (J 131 D) (E (J 131 D) D)))) (E (J 137 D) (E (J 143 D) (E (J 143 D) D)))) D) D) (E (J 185 D) (E (J 197 D) (E (J 197 D) D)))) D) D) (E (J 327 D) (E (J 383 D) (E (J 385 D) D)))) D) (E (J 897 D) (E (J 1705 D) (E (J 1741 D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) (E (J 87 D) D))) D) (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 101 D) (E (J 103 D) D))) (E (J 105 D) (E (J 107 D) D))) D) (E (J 115 D) (E (J 117 D) D))) D) D) (E (J 137 D) (E (J 143 D) D))) (E (J 149 D) (E (J 155 D) D))) D) D) (E (J 207 D) (E (J 223 D) D))) D) D) (E (J 405 D) (E (J 493 D) D))) D) (E (J 1871 D) (E (J 164295 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 137 D) D)) (E (J 149 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 407 D) D)) D) (E (J 1921 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk184 : (State.power 85 108 41 1 2).Closed :=
  checkCertificate_sound cert_chunk184 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk185 : Certificate := (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) (E (J 105 D) D))) D) D) (E (J 113 D) (E (J 115 D) D))) D) (E (J 121 D) (E (J 123 D) D))) D) D) (E (J 139 D) (E (J 141 D) D))) (E (J 145 D) (E (J 151 D) D))) D) (E (J 165 D) (E (J 173 D) D))) D) D) (E (J 219 D) (E (J 233 D) D))) (E (J 249 D) (E (J 267 D) D))) D) D) (E (J 469 D) (E (J 561 D) D))) D) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 147 D) D)) D) (E (J 167 D) D)) D) D) (E (J 219 D) D)) (E (J 249 D) D)) D) D) (E (J 473 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk185 : (State.power 85 108 37 2 2).Closed :=
  checkCertificate_sound cert_chunk185 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk186 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 65 D) (E (J 67 D) (E (J 67 D) D)))) (E (P (P D D) (E (J 67 D) (E (J 69 D) D))) (E (P (P D D) (E (J 67 D) D)) D)))) D) D) (E (P (P (P (P (P (P (P D (E D (E (J 69 D) (E (J 69 D) D)))) D) D) (E (J 75 D) (E (J 77 D) (E (J 77 D) D)))) (E (J 79 D) (E (J 81 D) (E (J 81 D) D)))) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 77 D) (E (J 79 D) D))) (E (J 81 D) (E (J 83 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) D)))) D) D) (S (State.power 85 108 47 1 2) chunk182)) D) (S (State.power 85 108 43 1 2) chunk183)) (S (State.power 85 108 41 1 2) chunk184)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) (E (J 97 D) D))) D) D) (E (J 105 D) (E (J 105 D) D))) D) (E (J 111 D) (E (J 113 D) D))) D) D) (E (J 125 D) (E (J 129 D) (E (J 129 D) D)))) (E (J 131 D) (E (J 135 D) (E (J 135 D) D)))) D) (E (J 149 D) (E (J 153 D) (E (J 153 D) D)))) D) D) (E (J 189 D) (E (J 199 D) (E (J 199 D) D)))) (E (J 211 D) (E (J 225 D) (E (J 225 D) D)))) D) D) (E (J 351 D) (E (J 401 D) (E (J 401 D) D)))) D) D) (E (J 2081 D) (E (J 26817 D) (E (J 35891 D) D))))) (S (State.power 85 108 37 2 2) chunk185)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk186 : (State.search 85 108 37 3).Closed :=
  checkCertificate_sound cert_chunk186 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk187 : Certificate := (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) (E (J 197 D) D))) D) D) D) (E (J 233 D) (E (J 241 D) D))) D) D) (E (J 287 D) (E (J 301 D) D))) D) (E (J 349 D) (E (J 369 D) D))) D) D) (E (J 543 D) (E (J 603 D) D))) (E (J 685 D) (E (J 791 D) D))) D) (E (J 1585 D) (E (J 2431 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 291 D) D)) D) (E (J 353 D) D)) D) D) (E (J 553 D) D)) (E (J 701 D) D)) D) (E (J 1671 D) D)) D)) (E (J 63 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk187 : (State.power 85 108 31 2 2).Closed :=
  checkCertificate_sound cert_chunk187 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk188 : Certificate := (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 249 D) D)) (E (J 259 D) D)) D) (E (J 287 D) D)) (E (J 303 D) (E (J 311 D) D))) D) (E (J 345 D) (E (J 357 D) D))) D) D) D) (E (J 505 D) (E (J 539 D) D))) D) D) (E (J 851 D) (E (J 969 D) D))) D) (E (J 1745 D) (E (J 2411 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 171 D) D)) D) D) (E (J 181 D) D)) D) (E (J 189 D) D)) D) D) D) D) D) D) (E (J 231 D) D)) D) (E (J 251 D) D)) (E (J 261 D) D)) D) (E (J 289 D) D)) (E (J 307 D) D)) D) (E (J 349 D) D)) D) D) D) (E (J 515 D) D)) D) D) (E (J 879 D) D)) D) (E (J 1875 D) D)) D)) (E (J 75 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk188 : (State.power 85 108 29 2 2).Closed :=
  checkCertificate_sound cert_chunk188 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk189 : Certificate := (P (P (P (P (S (State.search 85 108 37 3) chunk186) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) (E (J 131 D) D))) D) (E (J 137 D) (E (J 137 D) D))) (E (J 139 D) (E (J 141 D) D))) D) (E (J 147 D) (E (J 149 D) D))) (E (J 151 D) (E (J 153 D) D))) D) (E (J 161 D) (E (J 163 D) D))) D) D) D) (E (J 189 D) (E (J 193 D) D))) D) D) (E (J 223 D) (E (J 231 D) D))) D) (E (J 257 D) (E (J 269 D) D))) D) D) (E (J 351 D) (E (J 375 D) (E (J 375 D) D)))) (E (J 405 D) (E (J 439 D) (E (J 441 D) D)))) D) (E (J 609 D) (E (J 705 D) (E (J 705 D) D)))) D) D) (E (J 5183 D) D))) (S (State.power 85 108 31 2 2) chunk187))) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 141 D) D))) (E (J 141 D) (E (J 143 D) D))) D) D) (E (J 149 D) (E (J 151 D) D))) D) (E (J 155 D) (E (J 155 D) D))) D) D) D) D) D) D) (E (J 181 D) (E (J 185 D) D))) D) (E (J 193 D) (E (J 197 D) D))) (E (J 199 D) (E (J 203 D) D))) D) (E (J 215 D) (E (J 219 D) D))) (E (J 225 D) (E (J 229 D) D))) D) (E (J 247 D) (E (J 253 D) D))) D) D) D) (E (J 319 D) (E (J 333 D) D))) D) D) (E (J 429 D) (E (J 459 D) D))) D) (E (J 581 D) (E (J 639 D) D))) D) D) (E (J 1439 D) (E (J 1961 D) (E (J 1971 D) D)))) (E (J 3181 D) (E (J 8423 D) (E (J 8623 D) D))))) (S (State.power 85 108 29 2 2) chunk188)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk189 : (State.search 85 108 29 3).Closed :=
  checkCertificate_sound cert_chunk189 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk190 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 355 D) D)) D) (E (J 359 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 373 D) D)) D) D) (E (J 381 D) D)) D) D) D) D) D) D) (E (J 401 D) D)) D) (E (J 407 D) D)) (E (J 411 D) D)) D) (E (J 417 D) D)) D) D) D) D) D) D) (E (J 447 D) D)) D) D) D) D) (E (J 473 D) D)) (E (J 477 D) D)) D) (E (J 489 D) D)) D) D) (E (J 509 D) D)) (E (J 517 D) D)) D) D) (E (J 541 D) D)) D) D) (E (J 569 D) D)) D) D) (E (J 599 D) D)) D) D) D) D) (E (J 665 D) (E (J 673 D) D))) (E (J 681 D) (E (J 689 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk190 : (State.search 1955 2592 239 2).Closed :=
  checkCertificate_sound cert_chunk190 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk191 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) D) (E (J 535 D) D)) D) D) (E (J 541 D) D)) D) (E (J 545 D) D)) D) D) D) (E (J 555 D) D)) D) (E (J 561 D) D)) D) D) D) (E (J 571 D) D)) D) D) D) D) D) (E (J 589 D) D)) D) (E (J 597 D) D)) (E (J 599 D) D)) D) (E (J 607 D) D)) D) D) D) (E (J 621 D) D)) D) D) (E (J 633 D) D)) D) (E (J 641 D) D)) D) D) (E (J 655 D) D)) (E (J 659 D) D)) D) D) D) D) (E (J 685 D) D)) (E (J 689 D) D)) D) D) D) D) (E (J 719 D) D)) D) D) D) (E (J 745 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk191 : (State.search 44965 59724 401 2).Closed :=
  checkCertificate_sound cert_chunk191 _ (by decide +kernel)

end OddValuation17
