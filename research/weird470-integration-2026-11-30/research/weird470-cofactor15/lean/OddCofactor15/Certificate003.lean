import OddCofactor15.Certificate002
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk24 : Certificate := (E (J 13 (P (P (P (P (P (P (P (P (S (State.search 77 96 31 3) chunk16) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 69 D) D))) D) D) (E (J 81 D) (E (J 85 D) D))) D) (E (J 97 D) (E (J 103 D) D))) (E (J 109 D) (E (J 117 D) D))) D) (E (J 151 D) (E (J 171 D) D))) D) D) (E (J 671 D) (E (J 2077 D) (E (J 2227 D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 183 D) (E (J 211 D) D))) D) D) (E (J 2937 D) D)) (E (P (P (P (P (P (P D (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3325 D) D)) D)))) D) D) (S (State.power 77 96 23 1 2) chunk17)) D) (S (State.power 77 96 19 1 2) chunk18)) (S (State.power 77 96 17 1 2) chunk19)) D)) (E (J 15 (P (P (P (S (State.search 847 1064 23 3) chunk21) D) (E (J 119 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 279 D) D)) D) D) D) D) D) (E (J 303 D) D)) (E (J 309 D) D)) D) (E (J 319 D) D)) (E (J 325 D) D)) D) D) D) D) (E (J 359 D) D)) (E (J 367 D) D)) D) D) (E (J 393 D) D)) D) D) (E (J 429 D) D)) D) (E (J 457 D) D)) D) D) (E (J 513 D) D)) D) D) (E (J 589 D) D)) (E (J 621 D) D)) D) D) D) D) (E (J 885 D) D)) (E (J 975 D) D)) D) D) (E (J 1439 D) D)) D) (E (J 2193 D) D)) D) D) D)) (E (J 175 D) (E (J 179 D) D)))) (E (J 409 D) D))) (S (State.power 7 8 11 3 3) chunk23)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk24 : (State.power 7 8 11 1 3).Closed :=
  checkCertificate_sound cert_chunk24 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk25 : Certificate := (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P (P D (E (J 39 D) D)) D) D) D))) (E (P (P (P (P D (E (J 41 D) (E (J 41 D) D))) D) D) (E (J 51 D) (E (J 53 D) D))) (E (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 53 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 51 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 91 D) (E (J 101 D) D))) (E (J 115 D) (E (J 131 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 71 D) D)) D) D) (E (J 111 D) D)) (E (J 145 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) (E (J 121 D) D)) (E (J 165 D) D)) D) D) D)) D) (E (P (P D (E (P D D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk25 : (State.power 49 57 19 1 3).Closed :=
  checkCertificate_sound cert_chunk25 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk26 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E (J 43 D) (E (J 43 D) D))) D) (E (J 47 D) (E (J 49 D) D))) D) D) (E (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 49 D) D)) D) D) D))) (E (P (P (P (P (P (P (P D (E (J 45 D) (E (J 45 D) D))) (E (J 47 D) (E (J 47 D) D))) D) (E (J 53 D) (E (J 55 D) D))) D) D) (E (J 73 D) (E (J 79 D) D))) (E (P (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) (E (J 79 D) D)) D))) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) (E (J 65 D) D))) D) (E (J 73 D) (E (J 75 D) D))) (E (J 79 D) (E (J 83 D) D))) D) (E (J 99 D) (E (J 107 D) D))) D) D) (E (J 201 D) (E (J 251 D) D))) (E (J 353 D) (E (J 593 D) D))) D)) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) (E (J 121 D) D)) D) D) (E (J 315 D) D)) (E (J 979 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk26 : (State.search 833 1026 23 3).Closed :=
  checkCertificate_sound cert_chunk26 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk27 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) (E (J 95 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 95 D) D)) (E (J 107 D) D)) D) (E (J 147 D) D)) D) D) (E (J 581 D) D))) (E (J 31 D) D))) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 165 D) D)) D) D) (E (J 271 D) D)) D) (E (J 571 D) D)) (E (J 1563 D) D))) (E (J 43 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk27 : (State.search 14161 17499 19 3).Closed :=
  checkCertificate_sound cert_chunk27 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk28 : Certificate := (P (P (P (P (P D D) (E (P (P (P D (E (P D (E (J 35 D) (E (J 37 D) D))) (E (P (P D D) (E (J 37 D) D)) D))) D) D) (E (P (P (P (P D (E D D)) (E (P (P D D) (E (J 37 D) D)) D)) D) D) D))) D) (S (State.power 49 57 19 1 3) chunk25)) (E (P (P (S (State.search 833 1026 23 3) chunk26) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) (E (J 111 D) D))) D) D) (E (J 143 D) (E (J 153 D) D))) D) (E (J 199 D) (E (J 223 D) D))) (E (J 255 D) (E (J 301 D) D))) D) (E (J 751 D) (E (J 1611 D) D)))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 109 D) D)) (E (J 117 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 231 D) D)) D) (E (J 419 D) D)) (E (J 785 D) D)) D)) (E (J 39 D) D)))) (E (S (State.search 14161 17499 19 3) chunk27) (E (P (P (P (P D D) (E (J 29 D) D)) D) (E (J 39 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk28 : (State.search 49 57 17 4).Closed :=
  checkCertificate_sound cert_chunk28 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk29 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) (E (J 55 D) D))) D) (E (P (P (P D D) (E (J 55 D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (J 57 D) (E (J 59 D) D))) D) (E (J 65 D) (E (J 67 D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 67 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 81 D) D))) (E (J 85 D) (E (J 91 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 105 D) (E (J 109 D) D))) D) (E (J 131 D) (E (J 141 D) D))) (E (J 153 D) (E (J 169 D) D))) D) (E (J 255 D) (E (J 311 D) D))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 117 D) D)) D) (E (J 151 D) D)) (E (J 181 D) D)) D) (E (J 343 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk29 : (State.search 637 798 31 3).Closed :=
  checkCertificate_sound cert_chunk29 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk30 : Certificate := (P (P (P (P (S (State.search 637 798 31 3) chunk29) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 103 D) (E (J 105 D) D))) D) D) (E (J 135 D) (E (J 143 D) D))) D) (E (J 183 D) (E (J 203 D) D))) (E (J 229 D) (E (J 265 D) D))) D) (E (J 563 D) (E (J 941 D) D))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 115 D) D)) D) D) (E (J 159 D) D)) D) (E (J 231 D) D)) (E (J 313 D) D)) D) (E (J 1601 D) D))) D))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) (E (J 161 D) D)) (E (J 171 D) D)) D) (E (J 201 D) D)) D) D) (E (J 283 D) D)) (E (J 335 D) D)) D) D) (E (J 915 D) (E (J 1347 D) D))) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 229 D) D)) (E (J 251 D) D)) D) (E (J 317 D) D)) D) D) (E (J 583 D) D)) (E (J 857 D) D)) D)) (E (J 55 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk30 : (State.search 637 798 23 3).Closed :=
  checkCertificate_sound cert_chunk30 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk31 : Certificate := (P (P (P (S (State.search 637 798 23 3) chunk30) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 257 D) D)) (E (J 265 D) D)) D) D) (E (J 289 D) D)) D) (E (J 311 D) D)) D) D) D) D) D) D) (E (J 447 D) D)) D) (E (J 521 D) D)) (E (J 571 D) D)) D) (E (J 719 D) D)) (E (J 835 D) D)) D) (E (J 1259 D) D)) D) D) D)) (E (J 117 D) (E (J 119 D) D)))) (E (J 191 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 957 D) D)) (E (J 991 D) D)) D) D) (E (J 1107 D) D)) D) (E (J 1207 D) D)) (E (J 1267 D) D)) D) (E (J 1407 D) D)) D) D) D) D) D) (E (J 2189 D) D)) D) D) D) D) D) (E (J 5805 D) D)) (E (J 8231 D) D)) D) (E (J 59465 D) D))) (E (J 519 D) (E (J 577 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk31 : (State.search 637 798 17 3).Closed :=
  checkCertificate_sound cert_chunk31 _ (by decide +kernel)

end OddCofactor15
