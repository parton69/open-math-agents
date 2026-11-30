import OddValuation17.Certificate008

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk72 : Certificate := (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 103 D) (E (J 105 D) D))) D) D) (E (J 135 D) (E (J 143 D) (E (J 143 D) D)))) D) (E (J 183 D) (E (J 203 D) (E (J 203 D) D)))) (E (J 229 D) (E (J 265 D) (E (J 267 D) D)))) D) (E (J 563 D) (E (J 941 D) (E (J 959 D) D)))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 115 D) (E (J 121 D) D))) D) D) (E (J 159 D) (E (J 173 D) D))) D) (E (J 231 D) (E (J 265 D) D))) (E (J 313 D) (E (J 381 D) D))) D) (E (J 1601 D) D))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 161 D) D)) D) (E (J 235 D) D)) (E (J 317 D) D)) D) (E (J 1709 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk72 : (State.power 637 798 29 1 2).Closed :=
  checkCertificate_sound cert_chunk72 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk73 : Certificate := (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 185 D) D)) D) D) (E (J 229 D) D)) (E (J 251 D) D)) D) (E (J 317 D) (E (J 339 D) D))) D) D) (E (J 583 D) (E (J 689 D) D))) (E (J 857 D) (E (J 1131 D) D))) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) (E (J 149 D) D)) D) D) (E (J 169 D) D)) D) (E (J 187 D) D)) D) D) (E (J 233 D) D)) (E (J 255 D) D)) D) (E (J 325 D) D)) D) D) (E (J 611 D) D)) (E (J 919 D) D)) D)) (E (J 55 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk73 : (State.power 637 798 23 2 2).Closed :=
  checkCertificate_sound cert_chunk73 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk74 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) (E (J 215 D) D))) D) D) (E (J 225 D) (E (J 227 D) D))) (E (J 229 D) (E (J 231 D) D))) D) D) D) D) (E (J 257 D) (E (J 261 D) D))) (E (J 265 D) (E (J 269 D) D))) D) D) (E (J 289 D) (E (J 295 D) D))) D) (E (J 311 D) (E (J 317 D) D))) D) D) D) D) D) D) (E (J 447 D) (E (J 463 D) D))) D) (E (J 521 D) (E (J 545 D) D))) (E (J 571 D) (E (J 601 D) D))) D) (E (J 719 D) (E (J 771 D) D))) (E (J 835 D) (E (J 909 D) D))) D) (E (J 1259 D) (E (J 1453 D) D))) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk74 : (State.search 12103 15960 91 2).Closed :=
  checkCertificate_sound cert_chunk74 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk75 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 241 D) D)) D) (E (J 245 D) D)) (E (J 247 D) D)) D) (E (J 253 D) D)) D) D) D) D) D) (E (J 271 D) D)) D) D) D) D) D) (E (J 293 D) D)) (E (J 297 D) D)) D) (E (J 307 D) D)) (E (J 313 D) D)) D) D) D) D) (E (J 343 D) D)) (E (J 351 D) D)) D) D) (E (J 375 D) D)) D) D) (E (J 407 D) D)) D) (E (J 433 D) D)) D) D) (E (J 483 D) D)) D) D) (E (J 549 D) D)) (E (J 577 D) D)) D) D) D) D) (E (J 797 D) D)) (E (J 869 D) D)) D) D) (E (J 1223 D) D)) D) (E (J 1727 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk75 : (State.search 229957 304038 121 2).Closed :=
  checkCertificate_sound cert_chunk75 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk76 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 387 D) D)) D) (E (J 391 D) D)) D) D) (E (J 399 D) D)) D) D) (E (J 405 D) D)) D) D) D) (E (J 415 D) D)) D) D) (E (J 423 D) D)) D) (E (J 429 D) D)) (E (J 433 D) D)) D) D) D) D) (E (J 449 D) D)) D) D) (E (J 461 D) D)) D) D) D) D) D) D) (E (J 491 D) D)) D) (E (J 501 D) D)) (E (J 505 D) D)) D) (E (J 517 D) D)) D) D) D) D) D) D) (E (J 563 D) D)) D) D) D) D) (E (J 603 D) D)) (E (J 613 D) D)) D) (E (J 631 D) D)) D) D) (E (J 665 D) D)) (E (J 677 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk76 : (State.search 10829 14364 267 2).Closed :=
  checkCertificate_sound cert_chunk76 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk77 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 637 798 37 3) chunk70) D) D) (S (State.power 637 798 31 1 2) chunk71)) (S (State.power 637 798 29 1 2) chunk72)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) (E (J 105 D) D))) D) D) D) (E (J 115 D) (E (J 117 D) D))) D) D) (E (J 127 D) (E (J 129 D) D))) D) (E (J 139 D) (E (J 141 D) D))) D) D) (E (J 161 D) (E (J 167 D) D))) (E (J 171 D) (E (J 179 D) D))) D) (E (J 201 D) (E (J 211 D) D))) D) D) (E (J 283 D) (E (J 307 D) D))) (E (J 335 D) (E (J 371 D) D))) D) D) (E (J 915 D) (E (J 1347 D) (E (J 1359 D) D)))) D)) (S (State.power 637 798 23 2 2) chunk73))) D) (E (J 89 (S (State.search 12103 15960 91 2) chunk74)) (E (J 117 (P (S (State.search 229957 304038 121 2) chunk75) D)) (E (J 119 D) (E (J 119 D) D))))) (E (J 191 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 10829 14364 267 2) chunk76) D) (E (J 719 D) D)) D) D) (E (J 769 D) D)) D) D) (E (J 827 D) D)) D) D) D) D) (E (J 957 D) D)) (E (J 991 D) D)) D) D) (E (J 1109 D) D)) D) (E (J 1209 D) D)) (E (J 1267 D) D)) D) (E (J 1407 D) D)) D) D) D) D) D) (E (J 2189 D) D)) D) D) D) D) D) (E (J 5807 D) D)) (E (J 8235 D) D)) D) (E (J 59685 D) D))) (E (J 519 D) (E (J 577 D) (E (J 581 D) (E (J 581 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk77 : (State.search 637 798 17 3).Closed :=
  checkCertificate_sound cert_chunk77 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk78 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) (E (J 59 D) D))) D) D) (E (P (P (P (P D D) (E (J 59 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (J 65 D) (E (J 67 D) D))) D) D) (E (J 77 D) (E (J 81 D) D))) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 63 D) (E (J 63 D) D))) D) D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (J 85 D) (E (J 89 D) D))) D) (E (J 101 D) (E (J 107 D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) (E (J 73 D) D))) (E (J 75 D) (E (J 75 D) D))) D) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 109 D) (E (J 115 D) D))) D) (E (J 139 D) (E (J 149 D) D))) (E (J 163 D) (E (J 181 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 119 D) D)) D) (E (J 153 D) D)) (E (J 185 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk78 : (State.search 8281 10431 37 3).Closed :=
  checkCertificate_sound cert_chunk78 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk79 : Certificate := (P (P (P (S (State.search 8281 10431 37 3) chunk78) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) (E (J 87 D) D))) (E (J 89 D) (E (J 91 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 113 D) (E (J 115 D) D))) (E (J 119 D) (E (J 125 D) D))) D) D) (E (J 155 D) (E (J 165 D) D))) D) D) (E (J 245 D) (E (J 275 D) D))) D) (E (J 469 D) (E (J 625 D) D))) (E (J 983 D) (E (J 2289 D) D)))) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 137 D) D)) D) D) (E (J 185 D) D)) D) D) (E (J 327 D) D)) D) (E (J 895 D) D)) (E (J 101359 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk79 : (State.search 8281 10431 31 3).Closed :=
  checkCertificate_sound cert_chunk79 _ (by decide +kernel)

end OddValuation17
