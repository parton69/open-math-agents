import OddValuation17.Certificate089

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk720 : Certificate := (P (P (P (P (S (State.search 64757 83616 61 3) chunk719) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 243 D) D)) D) D) (E (J 303 D) D)) D) (E (J 369 D) D)) D) D) (E (J 597 D) D)) (E (J 771 D) D)) D) (E (J 2141 D) D)) D)) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 217 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 267 D) D)) (E (J 281 D) D)) D) (E (J 317 D) D)) D) D) D) (E (J 449 D) D)) D) D) (E (J 703 D) D)) D) (E (J 1221 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk720 : (State.search 64757 83616 53 3).Closed :=
  checkCertificate_sound cert_chunk720 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk721 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 64757 83616 53 3) chunk720) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 291 D) D)) D) (E (J 313 D) D)) D) D) D) D) D) D) (E (J 449 D) D)) D) (E (J 525 D) D)) (E (J 577 D) D)) D) (E (J 727 D) D)) (E (J 845 D) D)) D) (E (J 1283 D) D)) D) D) D)) D)) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 517 D) D)) (E (J 547 D) D)) D) D) (E (J 669 D) D)) D) (E (J 795 D) D)) D) D) D) D) D) D) (E (J 3461 D) D)) D)) D)) (E (J 123 (P (P (P (P (P (P (P (P (P D D) (E (J 1215 D) D)) (E (J 1391 D) D)) D) D) (E (J 2585 D) D)) D) (E (J 6745 D) D)) D)) D)) D) (E (J 183 D) (E (J 211 D) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk721 : (State.search 64757 83616 33 3).Closed :=
  checkCertificate_sound cert_chunk721 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk722 : Certificate := (P (P (P (P (P (P (P (S (State.search 77 96 43 4) chunk687) (E (S (State.search 3157 4032 43 3) chunk690) (E (P (P (S (State.search 129437 165408 47 3) chunk691) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 119 (P D D)) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 215 D) D)) D) D) (E (J 311 D) D)) (E (J 375 D) D)) D) D) (E (J 1283 D) D)) D)) D)) D))) D) (S (State.power 77 96 37 1 3) chunk698)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2387 3072 59 3) chunk700) D) D) (S (State.power 2387 3072 53 1 2) chunk701)) D) D) (S (State.power 2387 3072 47 1 2) chunk702)) D) (S (State.power 2387 3072 43 1 2) chunk703)) (S (State.power 2387 3072 41 1 2) chunk704)) D) (S (State.power 2387 3072 37 1 2) chunk705)) D) D) (E (P (S (State.search 73997 95328 35 3) chunk709) D) (E (P (P (P (P D D) (E (J 129 D) D)) D) D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2233 2880 59 3) chunk712) D) D) (S (State.power 2233 2880 53 1 2) chunk713)) D) D) (S (State.power 2233 2880 47 1 2) chunk714)) D) (S (State.power 2233 2880 43 1 2) chunk715)) (S (State.power 2233 2880 41 1 2) chunk716)) D) (E (J 151 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 82621 109440 185 2) chunk717) D) (E (J 943 D) D)) (E (J 1001 D) D)) D) D) (E (J 1241 D) D)) D) D) (E (J 1667 D) D)) D) (E (J 2205 D) D)) D) D) (E (J 4539 D) D)) D) D)) (E (J 169 D) (E (J 169 D) D)))) D) D) (E (J 671 D) (E (J 2075 D) (E (J 2225 D) D)))) (E (P (S (State.search 64757 83616 33 3) chunk721) (E (J 2937 D) D)) (E (P (P (P (P (P (P D (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3325 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk722 : (State.search 77 96 29 4).Closed :=
  checkCertificate_sound cert_chunk722 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk723 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P (P D D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) (E (J 141 D) D)) D) D) D) D) D) D) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 177 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) D) D) D) D) D) D) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 183 D) D)) D) (E (J 197 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk723 : (State.search 1771 2304 101 3).Closed :=
  checkCertificate_sound cert_chunk723 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk724 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 1771 2304 101 3) chunk723) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 141 D) D)) D) D) (E (J 149 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 163 D) D)) D) D) (E (J 171 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 217 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 267 D) D)) (E (J 281 D) D)) D) (E (J 317 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 263 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 339 D) D)) (E (J 363 D) D)) D) (E (J 425 D) D)) D) D) D) (E (J 699 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk724 : (State.search 1771 2304 83 3).Closed :=
  checkCertificate_sound cert_chunk724 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk725 : Certificate := (P (P (P (P (P (S (State.search 1771 2304 83 3) chunk724) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) (E (J 187 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) (E (J 227 D) D)) D) (E (J 241 D) D)) D) D) D) D) D) D) (E (J 313 D) D)) D) (E (J 349 D) D)) (E (J 371 D) D)) D) (E (J 427 D) D)) (E (J 465 D) D)) D) (E (J 573 D) D)) D) D) D) (E (J 1207 D) D)) D) D) (E (J 40447 D) D))) (E (J 83 (P (P D D) D)) D))) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) (E (J 185 D) D)) D) D) (E (J 191 D) D)) D) D) (E (J 199 D) D)) D) (E (J 205 D) D)) D) D) (E (J 215 D) D)) D) D) (E (J 229 D) D)) (E (J 233 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 269 D) D)) D) D) (E (J 297 D) D)) D) (E (J 319 D) D)) D) D) D) D) D) D) (E (J 461 D) D)) D) (E (J 543 D) D)) (E (J 597 D) D)) D) (E (J 761 D) D)) (E (J 891 D) D)) D) (E (J 1393 D) D)) D) D) D)) (E (J 91 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk725 : (State.search 1771 2304 73 3).Closed :=
  checkCertificate_sound cert_chunk725 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk726 : Certificate := (P (P (P (S (State.search 1771 2304 73 3) chunk725) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 197 D) D)) (E (J 199 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 215 D) D)) D) (E (J 223 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 249 D) D)) (E (J 255 D) D)) D) D) D) D) (E (J 291 D) D)) (E (J 301 D) D)) D) D) (E (J 335 D) D)) D) (E (J 363 D) D)) D) D) D) D) D) D) (E (J 561 D) D)) D) (E (J 683 D) D)) (E (J 775 D) D)) D) (E (J 1073 D) D)) (E (J 1349 D) D)) D) (E (J 2967 D) D)) D)) (E (J 95 D) D))) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) (E (J 217 D) D)) (E (J 219 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 237 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 263 D) D)) D) (E (J 273 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 315 D) D)) (E (J 325 D) D)) D) D) D) D) (E (J 385 D) D)) (E (J 401 D) D)) D) D) (E (J 463 D) D)) D) (E (J 519 D) D)) D) D) D) D) D) D) (E (J 1047 D) D)) D) (E (J 1581 D) D)) (E (J 2163 D) D)) D) (E (J 9737 D) D))) (E (J 103 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk726 : (State.search 1771 2304 67 3).Closed :=
  checkCertificate_sound cert_chunk726 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk727 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 241 D) D)) D) D) (E (J 247 D) D)) D) (E (J 251 D) D)) (E (J 255 D) D)) D) (E (J 259 D) D)) D) D) D) D) D) (E (J 277 D) D)) D) D) D) D) D) (E (J 301 D) D)) (E (J 307 D) D)) D) (E (J 317 D) D)) (E (J 323 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 363 D) D)) D) D) (E (J 391 D) D)) D) D) (E (J 425 D) D)) D) (E (J 453 D) D)) D) D) (E (J 507 D) D)) D) D) (E (J 581 D) D)) (E (J 613 D) D)) D) D) D) D) (E (J 869 D) D)) (E (J 955 D) D)) D) D) (E (J 1399 D) D)) D) (E (J 2101 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk727 : (State.search 108031 142848 127 2).Closed :=
  checkCertificate_sound cert_chunk727 _ (by decide +kernel)

end OddValuation17
